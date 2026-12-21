use std::cmp::{Ord, Ordering, PartialOrd};
use std::fmt;

use serde::{
    de::{self, Deserialize, Deserializer, Visitor},
    ser::{Serialize, Serializer},
};

use nom::branch::alt;
use nom::bytes::complete::tag;
use nom::character::complete::{anychar, digit1, space0, space1};
use nom::combinator::{all_consuming, eof, map, map_res, opt, peek};
use nom::error::context;
use nom::multi::{many_till, separated_list0};
use nom::sequence::{delimited, preceded, terminated, tuple};
use nom::{Err, IResult};

use crate::{
    extras, number, Identifier, SemverError, SemverErrorKind, SemverParseError, Version,
    MAX_SAFE_INTEGER,
};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct BoundSet {
    upper: Bound,
    lower: Bound,
}

impl BoundSet {
    /// The first major, minor or patch number of either bound that is
    /// larger than [`MAX_SAFE_INTEGER`].
    fn unsafe_component(&self) -> Option<u64> {
        [&self.lower, &self.upper]
            .iter()
            .find_map(|bound| match bound {
                Bound::Lower(predicate) | Bound::Upper(predicate) => predicate.unsafe_component(),
            })
    }

    fn new(lower: Bound, upper: Bound) -> Option<Self> {
        use Bound::*;
        use Predicate::*;

        match (lower, upper) {
            // No version precedes `0.0.0-0`, so a set ending below it
            // admits none.
            (_, Upper(Excluding(v))) if v == lowest_version() => None,
            (Lower(Excluding(v1)), Upper(Including(v2)))
            | (Lower(Including(v1)), Upper(Excluding(v2)))
                if v1 == v2 =>
            {
                None
            }
            (Lower(Including(v1)), Upper(Including(v2))) if v1 == v2 => Some(Self {
                lower: Lower(Including(v1)),
                upper: Upper(Including(v2)),
            }),
            (lower, upper) if lower < upper => Some(Self { lower, upper }),
            _ => None,
        }
    }

    /// Any version: what a wildcard such as `*`, `x`, `=*` or `^*` stands
    /// for. It has no bound of its own, so beside another comparator it
    /// leaves that comparator's bounds as they are, as npm drops it.
    fn any() -> Option<Self> {
        BoundSet::new(Bound::lower(), Bound::upper())
    }

    fn at_least(p: Predicate) -> Option<Self> {
        BoundSet::new(Bound::Lower(p), Bound::upper())
    }

    fn at_most(p: Predicate) -> Option<Self> {
        BoundSet::new(Bound::lower(), Bound::Upper(p))
    }

    fn exact(version: Version) -> Option<Self> {
        BoundSet::new(
            Bound::Lower(Predicate::Including(version.clone())),
            Bound::Upper(Predicate::Including(version)),
        )
    }

    fn satisfies(&self, version: &Version) -> bool {
        use Bound::*;
        use Predicate::*;

        let lower_bound = match &self.lower {
            Lower(Including(lower)) => lower <= version,
            Lower(Excluding(lower)) => lower < version,
            Lower(Unbounded) => true,
            _ => unreachable!(
                "There should not have been an upper bound: {:#?}",
                self.lower
            ),
        };

        let upper_bound = match &self.upper {
            Upper(Including(upper)) => version <= upper,
            Upper(Excluding(upper)) => version < upper,
            Upper(Unbounded) => true,
            _ => unreachable!(
                "There should not have been an lower bound: {:#?}",
                self.lower
            ),
        };

        if !lower_bound || !upper_bound {
            return false;
        }

        if version.is_prerelease() {
            let lower_version = match &self.lower {
                Lower(Including(v)) => Some(v),
                Lower(Excluding(v)) => Some(v),
                _ => None,
            };
            if let Some(lower_version) = lower_version {
                if lower_version.is_prerelease()
                    && version.major == lower_version.major
                    && version.minor == lower_version.minor
                    && version.patch == lower_version.patch
                {
                    return true;
                }
            }

            let upper_version = match &self.upper {
                Upper(Including(v)) => Some(v),
                Upper(Excluding(v)) => Some(v),
                _ => None,
            };
            if let Some(upper_version) = upper_version {
                if upper_version.is_prerelease()
                    && version.major == upper_version.major
                    && version.minor == upper_version.minor
                    && version.patch == upper_version.patch
                {
                    return true;
                }
            }

            return false;
        }

        true
    }

    fn allows_all(&self, other: &BoundSet) -> bool {
        self.effective_lower() <= other.effective_lower() && other.upper <= self.upper
    }

    /// The lower bound as `satisfies` reads it. A set without a lower bound
    /// admits a prerelease of `0.0.0` only if its upper bound is one, so
    /// otherwise it starts at `>=0.0.0`, and `*` is `>=0.0.0`.
    fn effective_lower(&self) -> Bound {
        use Bound::*;
        use Predicate::*;

        let admits_lowest_prereleases = match &self.upper {
            Upper(Including(v)) | Upper(Excluding(v)) => {
                v.is_prerelease() && (v.major, v.minor, v.patch) == (0, 0, 0)
            }
            _ => false,
        };
        match self.lower {
            Lower(Unbounded) if !admits_lowest_prereleases => {
                Lower(Including(Version::from((0, 0, 0))))
            }
            _ => self.lower.clone(),
        }
    }

    fn allows_any(&self, other: &BoundSet) -> bool {
        self.intersect_admitted(other).is_some()
    }

    /// The intersection as `effective_lower` reads both sets, so `*` and
    /// `0.0.0-0` share no version. A lower end that both sets leave open
    /// stays open.
    fn intersect_admitted(&self, other: &Self) -> Option<Self> {
        use Bound::*;
        use Predicate::*;

        let lower = std::cmp::max(self.effective_lower(), other.effective_lower());
        let upper = std::cmp::min(&self.upper, &other.upper);
        let set = BoundSet::new(lower, upper.clone())?;
        match (&self.lower, &other.lower) {
            (Lower(Unbounded), Lower(Unbounded)) => Some(BoundSet {
                lower: Lower(Unbounded),
                ..set
            }),
            _ => Some(set),
        }
    }

    /// Whether the set admits any version: `<0.0.0` admits only
    /// prereleases of `0.0.0`, and none of them.
    fn admits_a_version(&self) -> bool {
        BoundSet::new(self.effective_lower(), self.upper.clone()).is_some()
    }

    fn intersect(&self, other: &Self) -> Option<Self> {
        let lower = std::cmp::max(&self.lower, &other.lower);
        let upper = std::cmp::min(&self.upper, &other.upper);

        BoundSet::new(lower.clone(), upper.clone())
    }

    fn difference(&self, other: &Self) -> Option<Vec<Self>> {
        use Bound::*;
        use Predicate::*;

        // Take the difference from `>=0.0.0` when this set admits no
        // prerelease below it, so the prereleases of the other set's bounds
        // don't carry into the result. `*` minus `0.0.0-alpha` is `*`.
        let lower = self.effective_lower();
        if lower != self.lower {
            let floored = BoundSet::new(lower.clone(), self.upper.clone())?;
            return floored.difference(other).map(|sets| {
                sets.into_iter()
                    .map(|set| {
                        if set.lower == lower {
                            BoundSet {
                                lower: Lower(Unbounded),
                                ..set
                            }
                        } else {
                            set
                        }
                    })
                    .collect()
            });
        }

        if let Some(overlap) = self.intersect(other) {
            if &overlap == self {
                return None;
            }

            if self.lower < overlap.lower && overlap.upper < self.upper {
                // Either side can admit no version, as the part of `*` below
                // `>=0.0.0-0` does.
                return Some(
                    vec![
                        BoundSet::new(self.lower.clone(), Upper(overlap.lower.predicate().flip())),
                        BoundSet::new(Lower(overlap.upper.predicate().flip()), self.upper.clone()),
                    ]
                    .into_iter()
                    .flatten()
                    .collect(),
                );
            }

            if self.lower < overlap.lower {
                return BoundSet::new(self.lower.clone(), Upper(overlap.lower.predicate().flip()))
                    .map(|f| vec![f]);
            }

            BoundSet::new(Lower(overlap.upper.predicate().flip()), self.upper.clone())
                .map(|f| vec![f])
        } else {
            Some(vec![self.clone()])
        }
    }
}

impl fmt::Display for BoundSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Bound::*;
        use Predicate::*;
        match (&self.lower, &self.upper) {
            (Lower(Unbounded), Upper(Unbounded)) => write!(f, "*"),
            (Lower(Unbounded), Upper(Including(v))) => write!(f, "<={}", v),
            (Lower(Unbounded), Upper(Excluding(v))) => write!(f, "<{}", v),
            (Lower(Including(v)), Upper(Unbounded)) => write!(f, ">={}", v),
            (Lower(Excluding(v)), Upper(Unbounded)) => write!(f, ">{}", v),
            (Lower(Including(v)), Upper(Including(v2))) if v == v2 => write!(f, "{}", v),
            (Lower(Including(v)), Upper(Including(v2))) => write!(f, ">={} <={}", v, v2),
            (Lower(Including(v)), Upper(Excluding(v2))) => write!(f, ">={} <{}", v, v2),
            (Lower(Excluding(v)), Upper(Including(v2))) => write!(f, ">{} <={}", v, v2),
            (Lower(Excluding(v)), Upper(Excluding(v2))) => write!(f, ">{} <{}", v, v2),
            _ => unreachable!("does not make sense"),
        }
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash)]
enum Operation {
    Exact,
    GreaterThan,
    GreaterThanEquals,
    LessThan,
    LessThanEquals,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum Predicate {
    Excluding(Version), // < and >
    Including(Version), // <= and >=
    Unbounded,          // *
}

impl Predicate {
    /// The first major, minor or patch number of the version that is larger
    /// than [`MAX_SAFE_INTEGER`].
    fn unsafe_component(&self) -> Option<u64> {
        match self {
            Predicate::Including(version) | Predicate::Excluding(version) => {
                [version.major, version.minor, version.patch]
                    .iter()
                    .copied()
                    .find(|&component| component > MAX_SAFE_INTEGER)
            }
            Predicate::Unbounded => None,
        }
    }

    fn flip(self) -> Self {
        use Predicate::*;
        match self {
            Excluding(v) => Including(v),
            Including(v) => Excluding(v),
            Unbounded => Unbounded,
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum Bound {
    Lower(Predicate),
    Upper(Predicate),
}

impl Bound {
    fn upper() -> Self {
        Bound::Upper(Predicate::Unbounded)
    }

    fn lower() -> Self {
        Bound::Lower(Predicate::Unbounded)
    }

    fn predicate(self) -> Predicate {
        use Bound::*;

        match self {
            Lower(p) => p,
            Upper(p) => p,
        }
    }
}

/// Where a bound sits relative to the version it names: an upper `<v`
/// closes just below `v`, `>=v` and `<=v` sit on `v` itself, and a lower
/// `>v` opens just above it. Ordering two bounds is ordering the
/// positions they occupy on the version line.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Offset {
    JustBelow,
    On,
    JustAbove,
}

impl Bound {
    /// The version this bound names and the side of it the bound falls
    /// on. `None` for an unbounded end, which names no version.
    fn position(&self) -> Option<(&Version, Offset)> {
        use Bound::*;
        use Predicate::*;

        match self {
            Upper(Excluding(v)) => Some((v, Offset::JustBelow)),
            Upper(Including(v)) | Lower(Including(v)) => Some((v, Offset::On)),
            Lower(Excluding(v)) => Some((v, Offset::JustAbove)),
            Lower(Unbounded) | Upper(Unbounded) => None,
        }
    }
}

impl Ord for Bound {
    fn cmp(&self, other: &Self) -> Ordering {
        use Bound::*;
        use Predicate::*;

        match (self, other) {
            (Lower(Unbounded), Lower(Unbounded)) | (Upper(Unbounded), Upper(Unbounded)) => {
                Ordering::Equal
            }
            (Lower(Unbounded), _) | (_, Upper(Unbounded)) => Ordering::Less,
            (Upper(Unbounded), _) | (_, Lower(Unbounded)) => Ordering::Greater,
            _ => {
                let (this, this_offset) = self.position().expect("bound is not unbounded");
                let (that, that_offset) = other.position().expect("bound is not unbounded");
                this.cmp(that).then(this_offset.cmp(&that_offset))
            }
        }
    }
}

impl PartialOrd for Bound {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/**
Node-style semver range.

These ranges map mostly 1:1 to semver's except for some internal representation
details that allow some more interesting set-level operations.

For details on supported syntax, see https://github.com/npm/node-semver#advanced-range-syntax
*/
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Range(Vec<BoundSet>);

impl fmt::Display for Operation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Operation::*;
        match self {
            Exact => write!(f, ""),
            GreaterThan => write!(f, ">"),
            GreaterThanEquals => write!(f, ">="),
            LessThan => write!(f, "<"),
            LessThanEquals => write!(f, "<="),
        }
    }
}

impl Range {
    /**
    Parse a range from a string.
    */
    pub fn parse<S: AsRef<str>>(input: S) -> Result<Self, SemverError> {
        let input = input.as_ref();

        match all_consuming(range_set)(input) {
            Ok((_, range)) => Ok(range),
            Err(err) => Err(match err {
                Err::Error(e) | Err::Failure(e) => SemverError {
                    input: input.into(),
                    span: (e.input.as_ptr() as usize - input.as_ptr() as usize, 0).into(),
                    kind: if let Some(kind) = e.kind {
                        kind
                    } else if let Some(ctx) = e.context {
                        SemverErrorKind::Context(ctx)
                    } else {
                        SemverErrorKind::Other
                    },
                },
                Err::Incomplete(_) => SemverError {
                    input: input.into(),
                    span: (input.len() - 1, 0).into(),
                    kind: SemverErrorKind::IncompleteInput,
                },
            }),
        }
    }

    /**
    Creates a new range that matches any version.
    */
    pub fn any() -> Self {
        Self(vec![BoundSet::new(Bound::lower(), Bound::upper()).unwrap()])
    }

    /**
    Returns true if `version` is satisfied by this range.
    */
    pub fn satisfies(&self, version: &Version) -> bool {
        for range in &self.0 {
            if range.satisfies(version) {
                return true;
            }
        }

        false
    }

    /**
    Returns true if `other` is a strict superset of this range.
    */
    pub fn allows_all(&self, other: &Range) -> bool {
        // A range that admits no version is contained in every range.
        if other.0.is_empty() {
            return true;
        }
        for this in &self.0 {
            for that in &other.0 {
                if this.allows_all(that) {
                    return true;
                }
            }
        }

        false
    }

    /**
    Returns true if `other` has overlap with this range.
    */
    pub fn allows_any(&self, other: &Range) -> bool {
        for this in &self.0 {
            for that in &other.0 {
                if this.allows_any(that) {
                    return true;
                }
            }
        }

        false
    }

    /**
    Returns a new range that is the set-intersection between this range and `other`.
    */
    ///
    /// Pairing every alternative of `self` with every alternative of
    /// `other` keeps the whole product when the alternatives overlap, so
    /// a chain of intersections would multiply the alternative count on
    /// each step. Overlapping alternatives of the result are therefore
    /// merged whenever the merged alternative is satisfied by exactly the
    /// versions the two were, prereleases included. When nothing merges,
    /// the alternatives keep their order.
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        let mut sets = Vec::new();

        for lefty in &self.0 {
            for righty in &other.0 {
                if let Some(set) = lefty.intersect_admitted(righty) {
                    sets.push(set)
                }
            }
        }

        if sets.is_empty() {
            None
        } else {
            Some(Self(merge_overlapping(sets)))
        }
    }

    /**
    Returns a new range that is the set-difference between this range and `other`.
    */
    pub fn difference(&self, other: &Self) -> Option<Self> {
        if other.0.is_empty() {
            // Taking away a range that admits no version leaves this one.
            return (!self.0.is_empty()).then(|| self.clone());
        }
        let mut predicates = Vec::new();

        for lefty in &self.0 {
            for righty in &other.0 {
                if let Some(mut range) = lefty.difference(righty) {
                    predicates.append(&mut range)
                }
            }
        }

        if predicates.is_empty() {
            None
        } else {
            Some(Self(predicates))
        }
    }

    /**
    Returns the minimum version that satisfies this range.
    */
    pub fn min_version(&self) -> Option<Version> {
        // npm's `minVersion`: the lowest version, if the range admits it,
        // or else the lowest lower bound of any alternative, if the range
        // admits that. An alternative without a lower bound, such as the
        // empty `<0.0.0-0`, offers no candidate.
        let mut zero = Version::from((0, 0, 0));
        if self.satisfies(&zero) {
            return Some(zero);
        }
        zero.pre_release.push(Identifier::Numeric(0));
        if self.satisfies(&zero) {
            return Some(zero);
        }
        let min = self
            .0
            .iter()
            .filter_map(|range| match &range.lower {
                Bound::Lower(Predicate::Including(v)) => Some(v.clone()),
                Bound::Lower(Predicate::Excluding(v)) => {
                    let mut v = v.clone();
                    if v.is_prerelease() {
                        v.pre_release.push(Identifier::Numeric(0))
                    } else {
                        v.patch += 1;
                    }
                    Some(v)
                }
                _ => None,
            })
            .min()?;
        self.satisfies(&min).then_some(min)
    }
}

/// `sets` with each run of overlapping alternatives merged where
/// [`merge_exactly`] allows it, or `sets` unchanged when none merges.
fn merge_overlapping(sets: Vec<BoundSet>) -> Vec<BoundSet> {
    if sets.len() < 2 {
        return sets;
    }
    let mut sorted = sets.clone();
    sorted.sort_by(|a, b| a.lower.cmp(&b.lower).then_with(|| a.upper.cmp(&b.upper)));
    sorted.dedup();
    let mut merged: Vec<BoundSet> = Vec::with_capacity(sorted.len());
    for set in sorted {
        if let Some(last) = merged.last_mut() {
            if let Some(joined) = merge_exactly(last, &set) {
                *last = joined;
                continue;
            }
        }
        merged.push(set);
    }
    if merged.len() == sets.len() {
        sets
    } else {
        merged
    }
}

/// One alternative satisfied by exactly the versions `a` or `b` is, or
/// `None` when they do not overlap or when no single alternative is.
///
/// Release versions are satisfied by the merged interval exactly when
/// they are by one of the two overlapping intervals. A prerelease is
/// satisfied only when a bound of its own alternative names a prerelease
/// of the same `major.minor.patch`, and merging drops two of the four
/// bounds, so each such `major.minor.patch` is checked separately.
fn merge_exactly(a: &BoundSet, b: &BoundSet) -> Option<BoundSet> {
    let joined = join_overlapping(a, b)?;
    let bounds = [&a.lower, &a.upper, &b.lower, &b.upper];
    let prerelease_tuples = bounds
        .iter()
        .copied()
        .filter_map(|bound| bound.position())
        .map(|(version, _)| version)
        .filter(|version| version.is_prerelease());
    for version in prerelease_tuples {
        let zone = prerelease_zone(version);
        let from_a = accepted_prereleases(a, version, &zone);
        let from_b = accepted_prereleases(b, version, &zone);
        let from_joined = accepted_prereleases(&joined, version, &zone);
        let union = match (from_a, from_b) {
            (None, None) => None,
            (Some(only), None) | (None, Some(only)) => Some(only),
            (Some(left), Some(right)) => Some(join_overlapping(&left, &right)?),
        };
        if union != from_joined {
            return None;
        }
    }
    Some(joined)
}

/// The interval `a` and `b` cover together, when they share a version.
fn join_overlapping(a: &BoundSet, b: &BoundSet) -> Option<BoundSet> {
    let (first, second) = if a.lower <= b.lower { (a, b) } else { (b, a) };
    if second.lower > first.upper {
        return None;
    }
    let upper = std::cmp::max(&first.upper, &second.upper);
    BoundSet::new(first.lower.clone(), upper.clone())
}

/// The prereleases of `version`'s `major.minor.patch` that `set`
/// accepts, as an interval.
fn accepted_prereleases(set: &BoundSet, version: &Version, zone: &BoundSet) -> Option<BoundSet> {
    let names_the_tuple = [&set.lower, &set.upper]
        .iter()
        .copied()
        .filter_map(|bound| bound.position())
        .any(|(bound_version, _)| {
            bound_version.is_prerelease() && same_tuple(bound_version, version)
        });
    if names_the_tuple {
        set.intersect(zone)
    } else {
        None
    }
}

/// Every prerelease of `version`'s `major.minor.patch`: from `-0` up to,
/// not including, the release.
fn prerelease_zone(version: &Version) -> BoundSet {
    let release = Version::from((version.major, version.minor, version.patch));
    let mut lowest = release.clone();
    lowest.pre_release.push(Identifier::Numeric(0));
    BoundSet::new(
        Bound::Lower(Predicate::Including(lowest)),
        Bound::Upper(Predicate::Excluding(release)),
    )
    .expect("a prerelease zone is never empty")
}

fn same_tuple(a: &Version, b: &Version) -> bool {
    a.major == b.major && a.minor == b.minor && a.patch == b.patch
}

/// `0.0.0-0`, which every other version follows.
fn lowest_version() -> Version {
    Version::from((0, 0, 0, 0))
}

impl fmt::Display for Range {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            // A range that admits no version, written as npm writes it.
            return write!(f, "<{}", lowest_version());
        }
        for (i, range) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, "||")?;
            }
            write!(f, "{}", range)?;
        }
        Ok(())
    }
}

impl std::str::FromStr for Range {
    type Err = SemverError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Range::parse(s)
    }
}

impl Serialize for Range {
    fn serialize<S>(&self, serializer: S) -> ::std::result::Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        // Serialize VersionReq as a string.
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Range {
    fn deserialize<D>(deserializer: D) -> ::std::result::Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct VersionReqVisitor;

        /// Deserialize `VersionReq` from a string.
        impl Visitor<'_> for VersionReqVisitor {
            type Value = Range;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("a SemVer version requirement as a string")
            }

            fn visit_str<E>(self, v: &str) -> ::std::result::Result<Self::Value, E>
            where
                E: de::Error,
            {
                Range::parse(v).map_err(de::Error::custom)
            }
        }

        deserializer.deserialize_str(VersionReqVisitor)
    }
}

// ---- Parser ----

/*
Grammar from https://github.com/npm/node-semver#range-grammar

range-set  ::= range ( logical-or range ) *
logical-or ::= ( ' ' ) * '||' ( ' ' ) *
range      ::= hyphen | simple ( ' ' simple ) * | ''
hyphen     ::= partial ' - ' partial
simple     ::= primitive | partial | tilde | caret
primitive  ::= ( '<' | '>' | '>=' | '<=' | '=' ) partial
partial    ::= xr ( '.' xr ( '.' xr qualifier ? )? )?
xr         ::= 'x' | 'X' | '*' | nr
nr         ::= '0' | ['1'-'9'] ( ['0'-'9'] ) *
tilde      ::= '~' partial
caret      ::= '^' partial
qualifier  ::= ( '-' pre )? ( '+' build )?
pre        ::= parts
build      ::= parts
parts      ::= part ( '.' part ) *
part       ::= nr | [-0-9A-Za-z]+


Loose mode (all LHS are invalid in strict mode):
* 01.02.03 -> 1.2.3
* 1.2.3alpha -> 1.2.3-alpha
* v 1.2.3 -> 1.2.3 (v1.2.3 is actually a valid "plain" version)
* =1.2.3 -> 1.2.3 (already a valid range)
* - 10 -> >=10.0.0 <11.0.0
* 1.2.3 foo 4.5.6 -> 1.2.3 4.5.6
* 1.2.3.4 -> invalid range
* foo -> invalid range
* 1.2beta4 -> invalid range

TODO: add tests for all these
*/

/// What a comparator, or a whole comparator set, reads as.
enum Parsed {
    /// The versions in a set of bounds.
    Set(BoundSet),
    /// No version, such as `>*`, `<0.0.0-0` or `>2.0.0 <1.0.0`.
    Empty,
    /// Nothing: a token that is not a comparator, which is skipped.
    Nothing,
}

impl From<Option<BoundSet>> for Parsed {
    fn from(set: Option<BoundSet>) -> Self {
        set.map_or(Parsed::Empty, Parsed::Set)
    }
}

// range-set ::= range ( logical-or range ) *
fn range_set(input: &str) -> IResult<&str, Range, SemverParseError<&str>> {
    map_res(separated_list0(logical_or, range), |alternatives| {
        if alternatives
            .iter()
            .all(|alternative| matches!(alternative, Parsed::Nothing))
        {
            return Err(SemverParseError {
                input,
                kind: Some(SemverErrorKind::NoValidRanges),
                context: None,
            });
        }
        // An alternative that admits no version drops out, as npm drops
        // null sets. When every alternative does, none is left.
        Ok(Range(
            alternatives
                .into_iter()
                .filter_map(|alternative| match alternative {
                    Parsed::Set(set) if set.admits_a_version() => Some(set),
                    _ => None,
                })
                .collect(),
        ))
    })(input)
}

// logical-or ::= ( ' ' ) * '||' ( ' ' ) *
fn logical_or(input: &str) -> IResult<&str, (), SemverParseError<&str>> {
    map(delimited(space0, tag("||"), space0), |_| ())(input)
}

/// The versions every comparator of a set admits: an empty set as soon
/// as two comparators share none, as npm reads it.
fn range(input: &str) -> IResult<&str, Parsed, SemverParseError<&str>> {
    // TODO: loose parsing means that `1.2.3 foo` translates to `1.2.3`, so we
    // need to do some stuff here to filter out unwanted BoundSets.
    map(separated_list0(space1, simple), |comparators| {
        comparators
            .into_iter()
            .fold(Parsed::Nothing, |acc, comparator| match (acc, comparator) {
                (acc, Parsed::Nothing) => acc,
                (Parsed::Empty, _) | (_, Parsed::Empty) => Parsed::Empty,
                (Parsed::Nothing, set) => set,
                (Parsed::Set(left), Parsed::Set(right)) => left.intersect(&right).into(),
            })
    })(input)
}

// simple ::= primitive | partial | tilde | caret | garbage
fn simple(input: &str) -> IResult<&str, Parsed, SemverParseError<&str>> {
    let (rest, parsed) = alt((
        map(
            terminated(hyphen, peek(alt((space1, tag("||"), eof)))),
            Parsed::from,
        ),
        map(
            terminated(primitive, peek(alt((space1, tag("||"), eof)))),
            Parsed::from,
        ),
        map(
            terminated(partial, peek(alt((space1, tag("||"), eof)))),
            Parsed::from,
        ),
        map(
            terminated(tilde, peek(alt((space1, tag("||"), eof)))),
            Parsed::from,
        ),
        map(
            terminated(caret, peek(alt((space1, tag("||"), eof)))),
            Parsed::from,
        ),
        garbage,
    ))(input)?;
    // A bound that a caret, tilde, x-range or `>` comparator derives by
    // incrementing a component can pass MAX_SAFE_INTEGER. npm rejects the
    // whole range then, and a `Failure` keeps the comparator from falling
    // back to `garbage`, which would drop it and widen the range.
    if let Some(value) = match &parsed {
        Parsed::Set(bound_set) => bound_set.unsafe_component(),
        Parsed::Empty | Parsed::Nothing => None,
    } {
        return Err(Err::Failure(SemverParseError {
            input,
            context: None,
            kind: Some(SemverErrorKind::MaxIntError(value)),
        }));
    }
    Ok((rest, parsed))
}

fn garbage(input: &str) -> IResult<&str, Parsed, SemverParseError<&str>> {
    map(
        many_till(anychar, alt((peek(space1), peek(tag("||")), eof))),
        |_| Parsed::Nothing,
    )(input)
}

// primitive  ::= ( '<' | '>' | '>=' | '<=' | '=' ) partial
fn primitive(input: &str) -> IResult<&str, Option<BoundSet>, SemverParseError<&str>> {
    use Operation::*;
    context(
        "operation range (ex: >= 1.2.3)",
        map(
            tuple((operation, preceded(space0, partial_version))),
            |parsed| match parsed {
                // A wildcard after `>=`, `<=` or `=` is the X-Range `*`, as
                // it is in npm: any version.
                (GreaterThanEquals | LessThanEquals | Exact, Partial { major: None, .. }) => {
                    BoundSet::any()
                }
                (GreaterThanEquals, partial) => {
                    BoundSet::at_least(Predicate::Including(partial.into()))
                }
                (
                    GreaterThan,
                    Partial {
                        major: Some(major),
                        minor: Some(minor),
                        patch: None,
                        ..
                    },
                ) => BoundSet::at_least(Predicate::Including((major, minor + 1, 0).into())),
                (
                    GreaterThan,
                    Partial {
                        major: Some(major),
                        minor: None,
                        patch: None,
                        ..
                    },
                ) => BoundSet::at_least(Predicate::Including((major + 1, 0, 0).into())),
                // No version lies above or below every version, so `>*` and
                // `<*` admit none, as in npm.
                (GreaterThan | LessThan, Partial { major: None, .. }) => None,
                (GreaterThan, partial) => BoundSet::at_least(Predicate::Excluding(partial.into())),
                (
                    LessThan,
                    Partial {
                        major: Some(major),
                        minor: Some(minor),
                        patch: None,
                        ..
                    },
                ) => BoundSet::at_most(Predicate::Excluding((major, minor, 0, 0).into())),
                (
                    LessThan,
                    Partial {
                        major,
                        minor,
                        patch,
                        pre_release,
                        build,
                        ..
                    },
                ) => BoundSet::at_most(Predicate::Excluding(Version {
                    major: major.unwrap_or(0),
                    minor: minor.unwrap_or(0),
                    patch: patch.unwrap_or(0),
                    build,
                    pre_release,
                })),
                // An omitted component after `<=` is an X-Range, and every
                // version the X stands for satisfies it: `<=7.x` is `<8.0.0-0`
                // and `<=0.7.x` is `<0.8.0-0`, the same expansion the
                // `GreaterThan` arms above and hyphen ranges below apply.
                (
                    LessThanEquals,
                    Partial {
                        major: Some(major),
                        minor: Some(minor),
                        patch: None,
                        ..
                    },
                ) => BoundSet::at_most(Predicate::Excluding((major, minor + 1, 0, 0).into())),
                (
                    LessThanEquals,
                    Partial {
                        major: Some(major),
                        minor: None,
                        patch: None,
                        ..
                    },
                ) => BoundSet::at_most(Predicate::Excluding((major + 1, 0, 0, 0).into())),
                (LessThanEquals, partial) => {
                    BoundSet::at_most(Predicate::Including(partial.into()))
                }
                (
                    Exact,
                    Partial {
                        major: Some(major),
                        minor: Some(minor),
                        patch: Some(patch),
                        pre_release,
                        ..
                    },
                ) => BoundSet::exact(Version {
                    major,
                    minor,
                    patch,
                    pre_release,
                    build: vec![],
                }),
                (
                    Exact,
                    Partial {
                        major: Some(major),
                        minor: Some(minor),
                        ..
                    },
                ) => BoundSet::new(
                    Bound::Lower(Predicate::Including((major, minor, 0).into())),
                    Bound::Upper(Predicate::Excluding(Version {
                        major,
                        minor: minor + 1,
                        patch: 0,
                        pre_release: vec![Identifier::Numeric(0)],
                        build: vec![],
                    })),
                ),
                (
                    Exact,
                    Partial {
                        major: Some(major), ..
                    },
                ) => BoundSet::new(
                    Bound::Lower(Predicate::Including((major, 0, 0).into())),
                    Bound::Upper(Predicate::Excluding(Version {
                        major: major + 1,
                        minor: 0,
                        patch: 0,
                        pre_release: vec![Identifier::Numeric(0)],
                        build: vec![],
                    })),
                ),
            },
        ),
    )(input)
}

fn operation(input: &str) -> IResult<&str, Operation, SemverParseError<&str>> {
    use Operation::*;
    alt((
        map(tag(">="), |_| GreaterThanEquals),
        map(tag(">"), |_| GreaterThan),
        map(tag("="), |_| Exact),
        map(tag("<="), |_| LessThanEquals),
        map(tag("<"), |_| LessThan),
    ))(input)
}

fn partial(input: &str) -> IResult<&str, Option<BoundSet>, SemverParseError<&str>> {
    context(
        "plain version range (ex: 1.2)",
        map(partial_version, |partial| match partial {
            Partial { major: None, .. } => BoundSet::any(),
            Partial {
                major: Some(major),
                minor: None,
                ..
            } => BoundSet::new(
                Bound::Lower(Predicate::Including((major, 0, 0).into())),
                Bound::Upper(Predicate::Excluding(Version {
                    major: major + 1,
                    minor: 0,
                    patch: 0,
                    pre_release: vec![Identifier::Numeric(0)],
                    build: vec![],
                })),
            ),
            Partial {
                major: Some(major),
                minor: Some(minor),
                patch: None,
                ..
            } => BoundSet::new(
                Bound::Lower(Predicate::Including((major, minor, 0).into())),
                Bound::Upper(Predicate::Excluding(Version {
                    major,
                    minor: minor + 1,
                    patch: 0,
                    pre_release: vec![Identifier::Numeric(0)],
                    build: vec![],
                })),
            ),
            partial => BoundSet::exact(partial.into()),
        }),
    )(input)
}

#[derive(Debug, Clone)]
struct Partial {
    major: Option<u64>,
    minor: Option<u64>,
    patch: Option<u64>,
    pre_release: Vec<Identifier>,
    build: Vec<Identifier>,
}

impl From<Partial> for Version {
    fn from(partial: Partial) -> Self {
        Version {
            major: partial.major.unwrap_or(0),
            minor: partial.minor.unwrap_or(0),
            patch: partial.patch.unwrap_or(0),
            pre_release: partial.pre_release,
            build: partial.build,
        }
    }
}

// partial ::= xr ( '.' xr ( '.' xr qualifier ? )? )?
// xr      ::= 'x' | 'X' | '*' | nr
// nr      ::= '0' | ['1'-'9'] ( ['0'-'9'] ) *
// NOTE: Loose mode means nr is actually just `['0'-'9']`.
fn partial_version(input: &str) -> IResult<&str, Partial, SemverParseError<&str>> {
    let (input, _) = opt(tag("v"))(input)?;
    let (input, _) = space0(input)?;
    let (input, major) = component(input)?;
    // npm ignores what follows a wildcard without validating it, so a
    // number there may exceed MAX_SAFE_INTEGER.
    let after = |wildcard: bool| {
        move |input| {
            if wildcard {
                alt((component, map(digit1, |_| None)))(input)
            } else {
                component(input)
            }
        }
    };
    let (input, minor) = opt(preceded(tag("."), after(major.is_none())))(input)?;
    let (input, patch) = opt(preceded(
        tag("."),
        after(major.is_none() || minor == Some(None)),
    ))(input)?;
    let (input, (pre, build)) = if patch.is_some() {
        extras(input)?
    } else {
        (input, (vec![], vec![]))
    };
    // A wildcard ends the version, and npm ignores what follows it:
    // `1.x.3` is `1.x`, and `x.1` is `x`.
    let minor = major.and(minor.flatten());
    let patch = minor.and(patch.flatten());
    let (pre_release, build) = if patch.is_some() {
        (pre, build)
    } else {
        (vec![], vec![])
    };
    Ok((
        input,
        Partial {
            major,
            minor,
            patch,
            pre_release,
            build,
        },
    ))
}

fn component(input: &str) -> IResult<&str, Option<u64>, SemverParseError<&str>> {
    alt((map(x_or_asterisk, |_| None), map(number, Some)))(input)
}

fn x_or_asterisk(input: &str) -> IResult<&str, (), SemverParseError<&str>> {
    map(alt((tag("x"), tag("X"), tag("*"))), |_| ())(input)
}

fn tilde_gt(input: &str) -> IResult<&str, Option<&str>, SemverParseError<&str>> {
    map(
        tuple((tag("~"), space0, opt(tag(">")), space0)),
        |(_, _, gt, _)| gt,
    )(input)
}

fn tilde(input: &str) -> IResult<&str, Option<BoundSet>, SemverParseError<&str>> {
    context(
        "tilde version range (ex: ~1.2.3)",
        map(tuple((tilde_gt, partial_version)), |parsed| match parsed {
            // A wildcard major or minor ends the version, and what follows
            // it is ignored, as it is in npm: `~*` is any version, and
            // `~1.x.3` is `~1`.
            (_, Partial { major: None, .. }) => BoundSet::any(),
            (
                _,
                Partial {
                    major: Some(major),
                    minor: None,
                    ..
                },
            ) => BoundSet::new(
                Bound::Lower(Predicate::Including((major, 0, 0).into())),
                Bound::Upper(Predicate::Excluding((major + 1, 0, 0, 0).into())),
            ),
            (
                Some(_gt),
                Partial {
                    major: Some(major),
                    minor: Some(minor),
                    patch,
                    pre_release,
                    ..
                },
            ) => BoundSet::new(
                Bound::Lower(Predicate::Including(Version {
                    major,
                    minor,
                    patch: patch.unwrap_or(0),
                    pre_release,
                    build: vec![],
                })),
                Bound::Upper(Predicate::Excluding((major, minor + 1, 0, 0).into())),
            ),
            (
                None,
                Partial {
                    major: Some(major),
                    minor: Some(minor),
                    patch: Some(patch),
                    pre_release,
                    ..
                },
            ) => BoundSet::new(
                Bound::Lower(Predicate::Including(Version {
                    major,
                    minor,
                    patch,
                    pre_release,
                    build: vec![],
                })),
                Bound::Upper(Predicate::Excluding((major, minor + 1, 0, 0).into())),
            ),
            (
                None,
                Partial {
                    major: Some(major),
                    minor: Some(minor),
                    patch: None,
                    ..
                },
            ) => BoundSet::new(
                Bound::Lower(Predicate::Including((major, minor, 0).into())),
                Bound::Upper(Predicate::Excluding((major, minor + 1, 0, 0).into())),
            ),
        }),
    )(input)
}

fn caret(input: &str) -> IResult<&str, Option<BoundSet>, SemverParseError<&str>> {
    context(
        "caret version range (ex: ^1.2.3)",
        map(
            preceded(tuple((tag("^"), space0)), partial_version),
            |parsed| match parsed {
                // A wildcard major or minor ends the version, and what
                // follows it is ignored, as it is in npm: `^*` is any
                // version, and `^1.x.3` is `^1`.
                Partial { major: None, .. } => BoundSet::any(),
                Partial {
                    major: Some(0),
                    minor: None,
                    ..
                } => BoundSet::at_most(Predicate::Excluding((1, 0, 0, 0).into())),
                Partial {
                    major: Some(0),
                    minor: Some(minor),
                    patch: None,
                    ..
                } => BoundSet::new(
                    Bound::Lower(Predicate::Including((0, minor, 0).into())),
                    Bound::Upper(Predicate::Excluding((0, minor + 1, 0, 0).into())),
                ),
                // TODO: can be compressed?
                Partial {
                    major: Some(major),
                    minor: None,
                    ..
                } => BoundSet::new(
                    Bound::Lower(Predicate::Including((major, 0, 0).into())),
                    Bound::Upper(Predicate::Excluding((major + 1, 0, 0, 0).into())),
                ),
                Partial {
                    major: Some(major),
                    minor: Some(minor),
                    patch: None,
                    ..
                } => BoundSet::new(
                    Bound::Lower(Predicate::Including((major, minor, 0).into())),
                    Bound::Upper(Predicate::Excluding((major + 1, 0, 0, 0).into())),
                ),
                Partial {
                    major: Some(major),
                    minor: Some(minor),
                    patch: Some(patch),
                    pre_release,
                    ..
                } => BoundSet::new(
                    Bound::Lower(Predicate::Including(Version {
                        major,
                        minor,
                        patch,
                        pre_release,
                        build: vec![],
                    })),
                    Bound::Upper(Predicate::Excluding(match (major, minor, patch) {
                        (0, 0, n) => Version::from((0, 0, n + 1, 0)),
                        (0, n, _) => Version::from((0, n + 1, 0, 0)),
                        (n, _, _) => Version::from((n + 1, 0, 0, 0)),
                    })),
                ),
            },
        ),
    )(input)
}

// hyphen ::= ' - ' partial /* loose */ | partial ' - ' partial
fn hyphen(input: &str) -> IResult<&str, Option<BoundSet>, SemverParseError<&str>> {
    context("hyphenated version range (ex: 1.2 - 2)", |input| {
        let (input, lower) = opt(partial_version)(input)?;
        let (input, _) = space1(input)?;
        let (input, _) = tag("-")(input)?;
        let (input, _) = space1(input)?;
        let (input, upper) = partial_version(input)?;
        // A wildcard end leaves that side of the range open, as in npm:
        // `* - 1.2.3` is `<=1.2.3`, and `1.2.3 - *` is `>=1.2.3`.
        let upper = match upper {
            Partial { major: None, .. } => Predicate::Unbounded,
            Partial {
                major: Some(major),
                minor: None,
                patch: None,
                ..
            } => Predicate::Excluding(Version {
                major: major + 1,
                minor: 0,
                patch: 0,
                pre_release: vec![Identifier::Numeric(0)],
                build: vec![],
            }),
            Partial {
                major: Some(major),
                minor: Some(minor),
                patch: None,
                ..
            } => Predicate::Excluding(Version {
                major,
                minor: minor + 1,
                patch: 0,
                pre_release: vec![Identifier::Numeric(0)],
                build: vec![],
            }),
            partial => Predicate::Including(partial.into()),
        };
        // Checked here because `BoundSet::new` drops a reversed pair, which
        // would hide the bound from the check in `simple`. The delimiter is
        // checked first, so a malformed endpoint still falls back to `garbage`.
        peek(alt((space1, tag("||"), eof)))(input)?;
        if let Some(value) = upper.unsafe_component() {
            return Err(Err::Failure(SemverParseError {
                input,
                context: None,
                kind: Some(SemverErrorKind::MaxIntError(value)),
            }));
        }
        let bounds = match lower {
            Some(lower @ Partial { major: Some(_), .. }) => BoundSet::new(
                Bound::Lower(Predicate::Including(lower.into())),
                Bound::Upper(upper),
            ),
            _ => BoundSet::at_most(upper),
        };
        Ok((input, bounds))
    })(input)
}

macro_rules! create_tests_for {
    ($func:ident $($name:ident => $version_range:expr , { $x:ident => $allows:expr, $y:ident => $denies:expr$(,)? }),+ ,$(,)?) => {

        #[cfg(test)]
        mod $func {
        use super::*;

            $(
                #[test]
                fn $name() {
                    let version_range = Range::parse($version_range).unwrap();

                    let allows: Vec<Range> = $allows.iter().map(|v| Range::parse(v).unwrap()).collect();
                    for version in &allows {
                        assert!(version_range.$func(version), "should have allowed: {}", version);
                    }

                    let ranges: Vec<Range> = $denies.iter().map(|v| Range::parse(v).unwrap()).collect();
                    for version in &ranges {
                        assert!(!version_range.$func(version), "should have denied: {}", version);
                    }
                }
            )+
        }
    }
}

create_tests_for! {
    // The function we are testing:
    allows_all

    greater_than_eq_123   => ">=1.2.3", {
        allows => [">=2.0.0", ">2", "2.0.0", "0.1 || 1.4", "1.2.3", "2 - 7", ">2.0.0"],
        denies => ["1.0.0", "<1.2", ">=1.2.2", "1 - 3", "0.1 || <1.2.0", ">1.0.0"],
    },

    greater_than_123      => ">1.2.3", {
        allows => [">=2.0.0", ">2", "2.0.0", "0.1 || 1.4", ">2.0.0"],
        denies => ["1.0.0", "<1.2", ">=1.2.3", "1 - 3", "0.1 || <1.2.0", "<=3"],
    },

    eq_123  => "1.2.3", {
        allows => ["1.2.3"],
        denies => ["1.0.0", "<1.2", "1.x", ">=1.2.2", "1 - 3", "0.1 || <1.2.0"],
    },

    lt_123  => "<1.2.3", {
        allows => ["<=1.2.0", "<1", "1.0.0", "0.1 || 1.4"],
        denies => ["1 - 3", ">1", "2.0.0", "2.0 || >9", ">1.0.0"],
    },

    lt_eq_123 => "<=1.2.3", {
        allows => ["<=1.2.0", "<1", "1.0.0", "0.1 || 1.4", "1.2.3"],
        denies => ["1 - 3", ">1.0.0", ">=1.0.0"],
    },

    eq_123_or_gt_400  => "1.2.3 || >4", {
        allows => [ "1.2.3", ">4", "5.x", "5.2.x", ">=8.2.1", "2.0 || 5.6.7"],
        denies => ["<2", "1 - 7", "1.9.4 || 2 - 3"],
    },

    between_two_and_eight => "2 - 8", {
        allows => [ "2.2.3", "4 - 5"],
        denies => ["1 - 4", "5 - 9", ">3", "<=5"],
    },
}

create_tests_for! {
    // The function we are testing:
    allows_any

    greater_than_eq_123   => ">=1.2.3", {
        allows => ["<=1.2.4", "3.0.0", "<2", ">=3", ">3.0.0", "<=1.2"],
        denies => ["<=1.2.0", "1.0.0", "<1"],
    },

    greater_than_123   => ">1.2.3", {
        allows => ["<=1.2.4", "3.0.0", "<2", ">=3", ">3.0.0", "<=1.2"],
        denies => ["<=1.2.3", "1.0.0", "<1"],
    },

    eq_123   => "1.2.3", {
        allows => ["1.2.3", "1 - 2", "<=1.2"],
        denies => ["<1.2.3", "1.0.0", ">4.5.6", ">5"],
    },

    lt_eq_123  => "<=1.2.3", {
        allows => ["<=1.2.0", "<1.0.0", "1.0.0", ">1.0.0", ">=1.2.0"],
        denies => ["4.5.6", ">2.0.0", ">=2.0.0"],
    },

    lt_123  => "<1.2.3", {
        allows => ["<=2.2.0", "<2.0.0", "1.0.0", ">1.0.0", ">=1.2.0"],
        denies => ["2.0.0", ">1.8.0", ">=1.8.0"],
    },

    between_two_and_eight => "2 - 8", {
        allows => ["2.2.3", "4 - 10", ">4", ">4.0.0", "<=4.0.0", "<9.1.2"],
        denies => [">10", "10 - 11", "0 - 1"],
    },

    eq_123_or_gt_400  => "1.2.3 || >4", {
        allows => [ "1.2.3", ">3", "5.x", "5.2.x", ">=8.2.1", "2 - 7", "2.0 || 5.6.7"],
        denies => [ "1.9.4 || 2 - 3"],
    },
}

#[cfg(test)]
mod intersection {
    use super::*;

    fn v(range: &'static str) -> Range {
        range.parse().unwrap()
    }

    #[test]
    fn gt_eq_123() {
        let base_range = v(">=1.2.3");

        let samples = vec![
            ("<=2.0.0", Some(">=1.2.3 <=2.0.0")),
            ("<2.0.0", Some(">=1.2.3 <2.0.0")),
            (">=2.0.0", Some(">=2.0.0")),
            (">2.0.0", Some(">2.0.0")),
            (">1.0.0", Some(">=1.2.3")),
            (">1.2.3", Some(">1.2.3")),
            ("<=1.2.3", Some("1.2.3")),
            ("2.0.0", Some("2.0.0")),
            ("1.1.1", None),
            ("<1.0.0", None),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn gt_123() {
        let base_range = v(">1.2.3");

        let samples = vec![
            ("<=2.0.0", Some(">1.2.3 <=2.0.0")),
            ("<2.0.0", Some(">1.2.3 <2.0.0")),
            (">=2.0.0", Some(">=2.0.0")),
            (">2.0.0", Some(">2.0.0")),
            ("2.0.0", Some("2.0.0")),
            (">1.2.3", Some(">1.2.3")),
            ("<=1.2.3", None),
            ("1.1.1", None),
            ("<1.0.0", None),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn eq_123() {
        let base_range = v("1.2.3");

        let samples = vec![
            ("<=2.0.0", Some("1.2.3")),
            ("<2.0.0", Some("1.2.3")),
            (">=2.0.0", None),
            (">2.0.0", None),
            ("2.0.0", None),
            ("1.2.3", Some("1.2.3")),
            (">1.2.3", None),
            ("<1.2.3", None),
            ("<=1.2.3", Some("1.2.3")),
            ("1.1.1", None),
            ("<1.0.0", None),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn lt_123() {
        let base_range = v("<1.2.3");

        let samples = vec![
            ("<=2.0.0", Some("<1.2.3")),
            ("<2.0.0", Some("<1.2.3")),
            (">=2.0.0", None),
            (">=1.0.0", Some(">=1.0.0 <1.2.3")),
            (">2.0.0", None),
            ("2.0.0", None),
            ("1.2.3", None),
            (">1.2.3", None),
            ("<=1.2.3", Some("<1.2.3")),
            ("1.1.1", Some("1.1.1")),
            ("<1.0.0", Some("<1.0.0")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn lt_eq_123() {
        let base_range = v("<=1.2.3");

        let samples = vec![
            ("<=2.0.0", Some("<=1.2.3")),
            ("<2.0.0", Some("<=1.2.3")),
            (">=2.0.0", None),
            (">=1.0.0", Some(">=1.0.0 <=1.2.3")),
            (">2.0.0", None),
            ("2.0.0", None),
            ("1.2.3", Some("1.2.3")),
            (">1.2.3", None),
            ("<=1.2.3", Some("<=1.2.3")),
            ("1.1.1", Some("1.1.1")),
            ("<1.0.0", Some("<1.0.0")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn multiple() {
        let base_range = v("<1 || 3 - 4");

        let samples = vec![("0.5 - 3.5.0", Some(">=0.5.0 <1.0.0||>=3.0.0 <=3.5.0"))];

        assert_ranges_match(base_range, samples);
    }

    fn assert_ranges_match(base: Range, samples: Vec<(&'static str, Option<&'static str>)>) {
        for (other, expected) in samples {
            let other = v(other);
            let resulting_range = base.intersect(&other).map(|v| v.to_string());
            assert_eq!(
                resulting_range.clone(),
                expected.map(|e| e.to_string()),
                "{} ∩ {} := {}",
                base,
                other,
                resulting_range.unwrap_or_else(|| "⊗".into())
            );
        }
    }
}

#[cfg(test)]
mod difference {
    use super::*;

    fn v(range: &'static str) -> Range {
        range.parse().unwrap()
    }

    #[test]
    fn gt_eq_123() {
        let base_range = v(">=1.2.3");

        let samples = vec![
            ("<=2.0.0", Some(">2.0.0")),
            ("<2.0.0", Some(">=2.0.0")),
            (">=2.0.0", Some(">=1.2.3 <2.0.0")),
            (">2.0.0", Some(">=1.2.3 <=2.0.0")),
            (">1.0.0", None),
            (">1.2.3", Some("1.2.3")),
            ("<=1.2.3", Some(">1.2.3")),
            ("1.1.1", Some(">=1.2.3")),
            ("<1.0.0", Some(">=1.2.3")),
            ("2.0.0", Some(">=1.2.3 <2.0.0||>2.0.0")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn gt_123() {
        let base_range = v(">1.2.3");

        let samples = vec![
            ("<=2.0.0", Some(">2.0.0")),
            ("<2.0.0", Some(">=2.0.0")),
            (">=2.0.0", Some(">1.2.3 <2.0.0")),
            (">2.0.0", Some(">1.2.3 <=2.0.0")),
            (">1.0.0", None),
            (">1.2.3", None),
            ("<=1.2.3", Some(">1.2.3")),
            ("1.1.1", Some(">1.2.3")),
            ("<1.0.0", Some(">1.2.3")),
            ("2.0.0", Some(">1.2.3 <2.0.0||>2.0.0")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn eq_123() {
        let base_range = v("1.2.3");

        let samples = vec![
            ("<=2.0.0", None),
            ("<2.0.0", None),
            (">=2.0.0", Some("1.2.3")),
            (">2.0.0", Some("1.2.3")),
            (">1.0.0", None),
            (">1.2.3", Some("1.2.3")),
            ("1.2.3", None),
            ("<=1.2.3", None),
            ("1.1.1", Some("1.2.3")),
            ("<1.0.0", Some("1.2.3")),
            ("2.0.0", Some("1.2.3")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn lt_123() {
        let base_range = v("<1.2.3");

        let samples = vec![
            ("<=2.0.0", None),
            ("<2.0.0", None),
            (">=2.0.0", Some("<1.2.3")),
            (">2.0.0", Some("<1.2.3")),
            (">1.0.0", Some("<=1.0.0")),
            (">1.2.3", Some("<1.2.3")),
            ("<=1.2.3", None),
            ("1.1.1", Some("<1.1.1||>1.1.1 <1.2.3")),
            ("<1.0.0", Some(">=1.0.0 <1.2.3")),
            ("2.0.0", Some("<1.2.3")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn lt_eq_123() {
        let base_range = v("<=1.2.3");

        let samples = vec![
            ("<=2.0.0", None),
            ("<2.0.0", None),
            (">=2.0.0", Some("<=1.2.3")),
            (">2.0.0", Some("<=1.2.3")),
            (">1.0.0", Some("<=1.0.0")),
            (">1.2.3", Some("<=1.2.3")),
            ("<=1.2.3", None),
            ("1.1.1", Some("<1.1.1||>1.1.1 <=1.2.3")),
            ("<1.0.0", Some(">=1.0.0 <=1.2.3")),
            ("2.0.0", Some("<=1.2.3")),
        ];

        assert_ranges_match(base_range, samples);
    }

    #[test]
    fn multiple() {
        let base_range = v("<1 || 3 - 4");

        let samples = vec![("0.5 - 3.5.0", Some("<0.5.0||>3.5.0 <5.0.0-0"))];

        assert_ranges_match(base_range, samples);
    }

    fn assert_ranges_match(base: Range, samples: Vec<(&'static str, Option<&'static str>)>) {
        for (other, expected) in samples {
            let other = v(other);
            let resulting_range = base.difference(&other).map(|v| v.to_string());
            assert_eq!(
                resulting_range.clone(),
                expected.map(|e| e.to_string()),
                "{} \\ {} := {}",
                base,
                other,
                resulting_range.unwrap_or_else(|| "⊗".into())
            );
        }
    }
}

#[cfg(test)]
mod satisfies_ranges_tests {
    use super::*;

    macro_rules! refute {
        ($e:expr) => {
            assert!(!$e)
        };
        ($e:expr, $msg:expr) => {
            assert!(!$e, $msg)
        };
    }

    #[test]
    fn greater_than_equals() {
        let parsed = Range::parse(">=1.2.3").expect("unable to parse");

        refute!(parsed.satisfies(&(0, 2, 3).into()), "major too low");
        refute!(parsed.satisfies(&(1, 1, 3).into()), "minor too low");
        refute!(parsed.satisfies(&(1, 2, 2).into()), "patch too low");
        assert!(parsed.satisfies(&(1, 2, 3).into()), "exact");
        assert!(parsed.satisfies(&(2, 2, 3).into()), "above");
    }

    #[test]
    fn greater_than() {
        let parsed = Range::parse(">1.2.3").expect("unable to parse");

        refute!(parsed.satisfies(&(0, 2, 3).into()), "major too low");
        refute!(parsed.satisfies(&(1, 1, 3).into()), "minor too low");
        refute!(parsed.satisfies(&(1, 2, 2).into()), "patch too low");
        refute!(parsed.satisfies(&(1, 2, 3).into()), "exact");
        assert!(parsed.satisfies(&(1, 2, 4).into()), "above");
    }

    #[test]
    fn exact() {
        let parsed = Range::parse("=1.2.3").expect("unable to parse");

        refute!(parsed.satisfies(&(1, 2, 2).into()), "patch too low");
        assert!(parsed.satisfies(&(1, 2, 3).into()), "exact");
        refute!(parsed.satisfies(&(1, 2, 4).into()), "above");
    }

    #[test]
    fn less_than() {
        let parsed = Range::parse("<1.2.3").expect("unable to parse");

        assert!(parsed.satisfies(&(0, 2, 3).into()), "major below");
        assert!(parsed.satisfies(&(1, 1, 3).into()), "minor below");
        assert!(parsed.satisfies(&(1, 2, 2).into()), "patch below");
        refute!(parsed.satisfies(&(1, 2, 3).into()), "exact");
        refute!(parsed.satisfies(&(1, 2, 4).into()), "above");
    }

    #[test]
    fn less_than_equals() {
        let parsed = Range::parse("<=1.2.3").expect("unable to parse");

        assert!(parsed.satisfies(&(0, 2, 3).into()), "major below");
        assert!(parsed.satisfies(&(1, 1, 3).into()), "minor below");
        assert!(parsed.satisfies(&(1, 2, 2).into()), "patch below");
        assert!(parsed.satisfies(&(1, 2, 3).into()), "exact");
        refute!(parsed.satisfies(&(1, 2, 4).into()), "above");
    }

    #[test]
    fn only_major() {
        let parsed = Range::parse("1").expect("unable to parse");

        refute!(parsed.satisfies(&(0, 2, 3).into()), "major below");
        assert!(parsed.satisfies(&(1, 0, 0).into()), "exact bottom of range");
        assert!(parsed.satisfies(&(1, 2, 2).into()), "middle");
        refute!(parsed.satisfies(&(2, 0, 0).into()), "exact top of range");
        refute!(parsed.satisfies(&(2, 7, 3).into()), "above");
    }

    #[test]
    fn pre_release_version() {
        let range = Range::parse("^2").unwrap();

        refute!(
            range.satisfies(&Version::parse("2.0.0-alpha.0").unwrap()),
            "below"
        );
        refute!(
            range.satisfies(&Version::parse("2.1.0-alpha.0").unwrap()),
            "above but pre-release"
        );
    }

    #[test]
    fn pre_release_range() {
        let range = Range::parse("^1.2.3-rc.4").unwrap();

        refute!(range.satisfies(&Version::parse("1.2.2").unwrap()), "below");
        assert!(
            range.satisfies(&Version::parse("1.2.3").unwrap()),
            "equal non-prerelease"
        );
        assert!(range.satisfies(&Version::parse("1.2.4").unwrap()), "above");
    }

    #[test]
    fn pre_release_version_and_range() {
        let range = Range::parse("^1.2.3-rc.4").unwrap();

        refute!(
            range.satisfies(&Version::parse("1.2.3-rc.3").unwrap()),
            "below"
        );
        assert!(
            range.satisfies(&Version::parse("1.2.3-rc.4").unwrap()),
            "equal"
        );
        assert!(
            range.satisfies(&Version::parse("1.2.3-rc.5").unwrap()),
            "above"
        );
        refute!(
            range.satisfies(&Version::parse("1.2.4-rc.6").unwrap()),
            "above patch but pre-release"
        );
    }

    #[test]
    fn caret_wildcard() {
        let range = Range::parse("^*").unwrap();

        assert!(range.satisfies(&(0, 0, 0).into()), "lowest release");
        assert!(range.satisfies(&(1, 2, 3).into()), "release");
        refute!(
            range.satisfies(&Version::parse("1.2.3-alpha").unwrap()),
            "pre-release"
        );
    }

    #[test]
    fn greater_than_wildcard() {
        let range = Range::parse(">*").unwrap();

        refute!(range.satisfies(&(0, 0, 0).into()), "lowest release");
        refute!(range.satisfies(&(1, 2, 3).into()), "release");
        refute!(
            range.satisfies(&Version::parse("0.0.0-0").unwrap()),
            "lowest pre-release"
        );
    }

    /// `allows_any` leaves out the pre-release rule that `satisfies`
    /// applies, so a pre-release of 0.0.0 shows whether `<*` ends below
    /// every version or only below every release.
    #[test]
    fn less_than_wildcard() {
        let range = Range::parse("<*").unwrap();

        refute!(range.satisfies(&(0, 0, 0).into()), "lowest release");
        refute!(
            range.allows_any(&Range::parse("0.0.0-alpha").unwrap()),
            "pre-release of the lowest release"
        );
    }

    /// npm drops a wildcard beside another comparator, so the
    /// prerelease that comparator names is admitted.
    #[test]
    fn wildcard_beside_a_prerelease() {
        let alpha = Version::parse("0.0.0-alpha").unwrap();
        for range in ["* >=0.0.0-alpha", "^* >=0.0.0-alpha", "=* >=0.0.0-alpha"] {
            assert!(Range::parse(range).unwrap().satisfies(&alpha), "{}", range);
        }
        refute!(Range::parse("*").unwrap().satisfies(&alpha), "*");
    }

    #[test]
    fn wildcard_beside_an_empty_bound() {
        for range in ["* <0.0.0", "^* <0.0.0", "~* <0.0.0"] {
            let range = Range::parse(range).unwrap();
            assert!(!range.satisfies(&(0, 0, 0).into()), "{}", range);
            assert!(!range.satisfies(&(1, 0, 0).into()), "{}", range);
        }
    }

    #[test]
    fn disjoint_comparators() {
        let range = Range::parse(">2.0.0 <1.0.0").unwrap();

        refute!(range.satisfies(&(0, 5, 0).into()), "below both");
        refute!(range.satisfies(&(1, 5, 0).into()), "between");
        refute!(range.satisfies(&(3, 0, 0).into()), "above both");
        assert_eq!(range.min_version(), None);
    }

    #[test]
    fn a_range_that_admits_no_version() {
        let any = Range::any();
        for empty in [">*", "<*", "<0.0.0-0", ">2.0.0 <1.0.0"] {
            let empty = Range::parse(empty).unwrap();

            assert!(!empty.allows_any(&any), "{} allows any of *", empty);
            assert!(!any.allows_any(&empty), "* allows any of {}", empty);
            assert!(!empty.allows_any(&empty), "{} allows any of itself", empty);
            assert_eq!(any.difference(&empty), Some(any.clone()), "* - {}", empty);
            assert_eq!(empty.difference(&any), None, "{} - *", empty);
            assert_eq!(any.intersect(&empty), None, "* & {}", empty);
            assert_eq!(empty.min_version(), None, "min_version of {}", empty);
            assert!(any.allows_all(&empty), "* allows all of {}", empty);
            assert!(empty.allows_all(&empty), "{} allows all of itself", empty);
            assert!(!empty.allows_all(&any), "{} allows all of *", empty);
        }
    }

    /// The part of `*` below `>=0.0.0-0` admits no version, so taking
    /// away a range that starts there leaves only what lies above it.
    #[test]
    fn difference_from_the_lowest_version() {
        let range = Range::parse(">=0.0.0-0 <1.0.0").unwrap();

        assert_eq!(
            Range::any().difference(&range).unwrap().to_string(),
            ">=1.0.0"
        );
    }

    /// Without a lower bound, a set admits a prerelease of `0.0.0` only if
    /// its upper bound is one, so `*` admits what `>=0.0.0` admits.
    #[test]
    fn containment_below_the_lowest_release() {
        let parse = |range: &str| Range::parse(range).unwrap();
        for (range, other) in [
            (">=0.0.0", "*"),
            ("*", ">=0.0.0"),
            (">=0.0.0", "<1.0.0"),
            ("<0.0.0-beta", "<0.0.0-alpha"),
        ] {
            assert!(
                parse(range).allows_all(&parse(other)),
                "{} allows all of {}",
                range,
                other
            );
        }
        for (range, other) in [
            ("*", ">=0.0.0-alpha"),
            ("*", "<0.0.0-beta"),
            (">=0.0.0", "<0.0.0-beta"),
        ] {
            assert!(
                !parse(range).allows_all(&parse(other)),
                "{} allows all of {}",
                range,
                other
            );
        }
    }

    /// `*` admits no prerelease of `0.0.0`, so it shares none with a range
    /// that admits only those.
    #[test]
    fn intersection_below_the_lowest_release() {
        let parse = |range: &str| Range::parse(range).unwrap();
        for (range, other, expected) in [
            ("*", "0.0.0-0", None),
            ("*", "<0.0.0-beta", None),
            ("*", ">=0.0.0-alpha <1.0.0", Some(">=0.0.0 <1.0.0")),
            ("*", "<1.0.0", Some("<1.0.0")),
            ("<0.0.0-beta", "<0.0.0-alpha", Some("<0.0.0-alpha")),
        ] {
            let intersection = parse(range).intersect(&parse(other)).map(|r| r.to_string());
            assert_eq!(intersection.as_deref(), expected, "{} & {}", range, other);
            assert_eq!(
                parse(range).allows_any(&parse(other)),
                expected.is_some(),
                "{} allows any of {}",
                range,
                other
            );
        }
    }

    /// `<0.0.0` admits only prereleases of `0.0.0`, and none of them, but
    /// beside a bound that names one it admits that one.
    #[test]
    fn below_the_lowest_release() {
        assert_eq!(Range::parse("<0.0.0").unwrap().to_string(), "<0.0.0-0");
        let range = Range::parse("<0.0.0 >=0.0.0-0").unwrap();
        assert!(range.satisfies(&"0.0.0-0".parse().unwrap()));
    }

    /// A prerelease that `*` does not admit stays out of the difference.
    #[test]
    fn difference_of_a_lowest_prerelease() {
        let parse = |range: &str| Range::parse(range).unwrap();
        for (range, other, expected) in [
            ("*", "0.0.0-alpha", Some("*")),
            ("*", "<0.0.0-alpha", Some("*")),
            ("*", ">=0.0.0-alpha <1.0.0", Some(">=1.0.0")),
            ("*", "1.0.0", Some("<1.0.0||>1.0.0")),
            ("*", ">=0.0.0", None),
            (
                "<0.0.0-beta",
                "0.0.0-alpha",
                Some("<0.0.0-alpha||>0.0.0-alpha <0.0.0-beta"),
            ),
        ] {
            let difference = parse(range)
                .difference(&parse(other))
                .map(|r| r.to_string());
            assert_eq!(difference.as_deref(), expected, "{} - {}", range, other);
            if let Some(difference) = difference {
                let difference = parse(&difference);
                for version in ["0.0.0-0", "0.0.0-alpha", "0.0.0-beta.1"] {
                    let version = Version::parse(version).unwrap();
                    assert!(
                        !difference.satisfies(&version) || parse(range).satisfies(&version),
                        "{} - {} admits {}",
                        range,
                        other,
                        version
                    );
                }
            }
        }
    }
}

/// https://github.com/npm/node-semver/blob/master/test/fixtures/range-parse.js
#[cfg(test)]
mod tests {
    use super::*;
    use serde_derive::{Deserialize, Serialize};

    use pretty_assertions::assert_eq;

    macro_rules! range_parse_tests {
        ($($name:ident => $vals:expr),+ ,$(,)?) => {
            $(
                #[test]
                fn $name() {
                    let [input, expected] = $vals;

                    let parsed = Range::parse(input).expect("unable to parse");

                    assert_eq!(expected, parsed.to_string());
                }
            )+
        }

    }

    range_parse_tests![
        //       [input,   parsed and then `to_string`ed]
        exact => ["1.0.0", "1.0.0"],
        major_minor_patch_range => ["1.0.0 - 2.0.0", ">=1.0.0 <=2.0.0"],
        only_major_versions =>  ["1 - 2", ">=1.0.0 <3.0.0-0"],
        only_major_and_minor => ["1.0 - 2.0", ">=1.0.0 <2.1.0-0"],
        mixed_major_minor => ["1.2 - 3.4.5", ">=1.2.0 <=3.4.5"],
        mixed_major_minor_2 => ["1.2.3 - 3.4", ">=1.2.3 <3.5.0-0"],
        minor_minor_range => ["1.2 - 3.4", ">=1.2.0 <3.5.0-0"],
        single_sided_only_major => ["1", ">=1.0.0 <2.0.0-0"],
        single_sided_lower_equals_bound =>  [">=1.0.0", ">=1.0.0"],
        single_sided_lower_equals_bound_2 => [">=0.1.97", ">=0.1.97"],
        single_sided_lower_bound => [">1.0.0", ">1.0.0"],
        single_sided_upper_equals_bound => ["<=2.0.0", "<=2.0.0"],
        single_sided_upper_equals_bound_with_minor => ["<=2.0", "<2.1.0-0"],
        single_sided_upper_equals_bound_with_major => ["<=2", "<3.0.0-0"],
        single_sided_upper_equals_bound_with_major_x => ["<=16.x", "<17.0.0-0"],
        single_sided_upper_equals_bound_with_patch_x => ["<=1.2.x", "<1.3.0-0"],
        single_sided_upper_equals_bound_with_asterisk => ["<=*", "*"],
        single_sided_upper_bound => ["<2.0.0", "<2.0.0"],
        major_and_minor => ["2.3", ">=2.3.0 <2.4.0-0"],
        major_dot_x => ["2.x", ">=2.0.0 <3.0.0-0"],
        x_and_asterisk_version => ["2.x.x", ">=2.0.0 <3.0.0-0"],
        patch_x => ["1.2.x", ">=1.2.0 <1.3.0-0"],
        minor_asterisk_patch_asterisk => ["2.*.*", ">=2.0.0 <3.0.0-0"],
        patch_asterisk => ["1.2.*", ">=1.2.0 <1.3.0-0"],
        caret_zero => ["^0", "<1.0.0-0"],
        caret_zero_minor => ["^0.1", ">=0.1.0 <0.2.0-0"],
        caret_one => ["^1.0", ">=1.0.0 <2.0.0-0"],
        caret_minor => ["^1.2", ">=1.2.0 <2.0.0-0"],
        caret_patch => ["^0.0.1", ">=0.0.1 <0.0.2-0"],
        caret_with_patch =>   ["^0.1.2", ">=0.1.2 <0.2.0-0"],
        caret_with_patch_2 => ["^1.2.3", ">=1.2.3 <2.0.0-0"],
        tilde_one => ["~1", ">=1.0.0 <2.0.0-0"],
        tilde_minor => ["~1.0", ">=1.0.0 <1.1.0-0"],
        tilde_minor_2 => ["~2.4", ">=2.4.0 <2.5.0-0"],
        tilde_with_greater_than_patch => ["~>3.2.1", ">=3.2.1 <3.3.0-0"],
        tilde_major_minor_zero => ["~1.1.0", ">=1.1.0 <1.2.0-0"],
        grater_than_equals_one => [">=1", ">=1.0.0"],
        greater_than_one => [">1", ">=2.0.0"],
        less_than_one_dot_two => ["<1.2", "<1.2.0-0"],
        greater_than_one_dot_two => [">1.2", ">=1.3.0"],
        greater_than_with_prerelease => [">1.1.0-beta-10", ">1.1.0-beta-10"],
        either_one_version_or_the_other => ["0.1.20 || 1.2.4", "0.1.20||1.2.4"],
        either_one_version_range_or_another => [">=0.2.3 || <0.0.1", ">=0.2.3||<0.0.1"],
        either_x_version_works => ["1.2.x || 2.x", ">=1.2.0 <1.3.0-0||>=2.0.0 <3.0.0-0"],
        either_asterisk_version_works => ["1.2.* || 2.*", ">=1.2.0 <1.3.0-0||>=2.0.0 <3.0.0-0"],
        one_two_three_or_greater_than_four => ["1.2.3 || >4", "1.2.3||>=5.0.0"],
        any_version_asterisk => ["*", "*"],
        any_version_x => ["x", "*"],
        whitespace_1 => [">= 1.0.0", ">=1.0.0"],
        whitespace_2 => [">=  1.0.0", ">=1.0.0"],
        whitespace_3 => [">=   1.0.0", ">=1.0.0"],
        whitespace_4 => ["> 1.0.0", ">1.0.0"],
        whitespace_5 => [">  1.0.0", ">1.0.0"],
        whitespace_6 => ["<=   2.0.0", "<=2.0.0"],
        whitespace_7 => ["<= 2.0.0", "<=2.0.0"],
        whitespace_8 => ["<=  2.0.0", "<=2.0.0"],
        whitespace_9 => ["<    2.0.0", "<2.0.0"],
        whitespace_10 => ["<\t2.0.0", "<2.0.0"],
        whitespace_11 => ["^ 1", ">=1.0.0 <2.0.0-0"],
        whitespace_12 => ["~> 1", ">=1.0.0 <2.0.0-0"],
        whitespace_13 => ["~ 1.0", ">=1.0.0 <1.1.0-0"],
        beta          => ["^0.0.1-beta", ">=0.0.1-beta <0.0.2-0"],
        beta_tilde => ["~1.2.3-beta", ">=1.2.3-beta <1.3.0-0"],
        beta_4        => ["^1.2.3-beta.4", ">=1.2.3-beta.4 <2.0.0-0"],
        pre_release_on_both => ["1.0.0-alpha - 2.0.0-beta", ">=1.0.0-alpha <=2.0.0-beta"],
        single_sided_lower_bound_with_pre_release => [">1.0.0-alpha", ">1.0.0-alpha"],
        space_separated1 => [">=1.2.3 <4.5.6", ">=1.2.3 <4.5.6"],
        garbage1 => ["1.2.3 foo", "1.2.3"],
        garbage2 => ["foo 1.2.3", "1.2.3"],
        garbage3 => ["~1.y 1.2.3", "1.2.3"],
        garbage4 => ["1.2.3 ~1.y", "1.2.3"],
        loose1 => [">01.02.03", ">1.2.3"],
        loose2 => ["~1.2.3beta", ">=1.2.3-beta <1.3.0-0"],
        caret_weird => ["^ 1.2 ^ 1", ">=1.2.0 <2.0.0-0"],
        loose_eq1 => ["=0.7", ">=0.7.0 <0.8.0-0"],
        loose_eq2 => ["=1", ">=1.0.0 <2.0.0-0"],
        exact_asterisk => ["=*", "*"],
        exact_asterisk_spaced => ["= *", "*"],
        exact_x => ["=x", "*"],
        exact_upper_x => ["=X", "*"],
        exact_asterisk_full => ["=*.*.*", "*"],
        exact_v_asterisk => ["=v*", "*"],
        exact_x_minor => ["=x.1", "*"],
        exact_asterisk_in_range => ["=* <2.0.0", "<2.0.0"],
        exact_asterisk_or => ["=* || 1.0.0", "*||1.0.0"],
        tilde_asterisk => ["~*", "*"],
        tilde_asterisk_spaced => ["~ *", "*"],
        tilde_x => ["~x", "*"],
        tilde_x_minor_x => ["~x.x", "*"],
        tilde_asterisk_minor => ["~*.1", "*"],
        tilde_v_asterisk => ["~v*", "*"],
        tilde_greater_than_asterisk => ["~>*", "*"],
        tilde_greater_than_x_spaced => ["~ > x", "*"],
        tilde_minor_x_patch => ["~0.x.0", ">=0.0.0 <1.0.0-0"],
        tilde_greater_than_minor_x_patch => ["~>1.x.3", ">=1.0.0 <2.0.0-0"],
        tilde_asterisk_in_range => [">=1.0.0 ~*", ">=1.0.0"],
        caret_asterisk => ["^*", "*"],
        caret_asterisk_spaced => ["^ *", "*"],
        caret_x => ["^x", "*"],
        caret_x_minor_x => ["^x.x", "*"],
        caret_asterisk_minor => ["^*.1", "*"],
        caret_v_asterisk => ["^v*", "*"],
        caret_minor_x_patch => ["^1.x.3", ">=1.0.0 <2.0.0-0"],
        caret_zero_minor_x_patch => ["^0.x.1", "<1.0.0-0"],
        caret_asterisk_in_range => ["^* <2.0.0", "<2.0.0"],
        caret_asterisk_or => ["^* || 1.0.0", "*||1.0.0"],
        greater_than_asterisk => [">*", "<0.0.0-0"],
        greater_than_asterisk_spaced => ["> *", "<0.0.0-0"],
        greater_than_x => [">x", "<0.0.0-0"],
        greater_than_upper_x => [">X", "<0.0.0-0"],
        greater_than_x_full => [">x.x.x", "<0.0.0-0"],
        greater_than_v_asterisk => [">v*", "<0.0.0-0"],
        greater_than_asterisk_or => [">* || 1.0.0", "1.0.0"],
        less_than_asterisk => ["<*", "<0.0.0-0"],
        less_than_upper_x => ["<X", "<0.0.0-0"],
        // A wildcard beside another comparator leaves that comparator's
        // bounds, as npm drops it.
        asterisk_in_range => ["* >=0.0.0-alpha", ">=0.0.0-alpha"],
        caret_asterisk_prerelease => ["^* >=0.0.0-alpha", ">=0.0.0-alpha"],
        asterisk_after_range => ["<2.0.0 *", "<2.0.0"],
        greater_than_equals_asterisk => [">=*", "*"],
        greater_than_equals_asterisk_in_range => [">=* <2.0.0", "<2.0.0"],
        hyphen_asterisk_lower => ["* - 1.2.3", "<=1.2.3"],
        hyphen_asterisk_upper => ["1.2.3 - *", ">=1.2.3"],
        hyphen_asterisks => ["* - *", "*"],
        // A set that admits no version reads as no version at all, and an
        // alternative that admits none drops out, as in npm.
        empty_intersection => [">2.0.0 <1.0.0", "<0.0.0-0"],
        empty_intersection_or => [">2.0.0 <1.0.0 || 1.0.0", "1.0.0"],
        asterisk_below_nothing => ["^* <0.0.0-0", "<0.0.0-0"],
        greater_than_asterisk_in_range => [">* 1.0.0", "<0.0.0-0"],
        nothing_but_empty_sets => ["<x <* || >* 2.x", "<0.0.0-0"],
        lowest_version_bound => ["<0.0.0-0", "<0.0.0-0"],
        reversed_hyphen => ["2.0.0 - 1.0.0", "<0.0.0-0"],
        // A wildcard ends the version: what follows it is ignored.
        greater_than_minor_x_patch => [">1.x.3", ">=2.0.0"],
        greater_than_equals_minor_x_patch => [">=1.x.3", ">=1.0.0"],
        less_than_minor_x_patch => ["<1.x.3", "<1.0.0"],
        less_than_equals_minor_x_patch => ["<=1.x.3", "<2.0.0-0"],
        greater_than_patch_x_prerelease => [">1.2.x-beta", ">=1.3.0"],
        x_minor_patch => ["x.1.2", "*"],
        // What follows a wildcard is not validated, so it can pass
        // MAX_SAFE_INTEGER.
        minor_x_huge_patch => ["1.x.99999999999999999", ">=1.0.0 <2.0.0-0"],
        x_huge_minor => ["x.99999999999999999", "*"],
        hyphen_minor_x_huge_patch => ["1.x - 2.*.99999999999999999", ">=1.0.0 <3.0.0-0"],
        tilde_minor_x_huge_patch => ["~1.x.99999999999999999", ">=1.0.0 <2.0.0-0"],
        consistent => ["^1.0.1", ">=1.0.1 <2.0.0-0"],
        consistent2 => [">=1.0.1 <2.0.0-0", ">=1.0.1 <2.0.0-0"],
    ];

    #[derive(Serialize, Deserialize, Eq, PartialEq)]
    struct WithVersionReq {
        req: Range,
    }

    #[test]
    fn read_version_req_from_string() {
        let v: WithVersionReq = serde_json::from_str(r#"{"req":"^1.2.3"}"#).unwrap();

        assert_eq!(v.req, "^1.2.3".parse().unwrap(),);
    }

    #[test]
    fn serialize_a_versionreq_to_string() {
        let output = serde_json::to_string(&WithVersionReq {
            req: Range(vec![BoundSet::at_most(Predicate::Excluding(
                "1.2.3".parse().unwrap(),
            ))
            .unwrap()]),
        })
        .unwrap();
        let expected: String = r#"{"req":"<1.2.3"}"#.into();

        assert_eq!(output, expected);
    }

    #[test]
    fn a_derived_bound_past_max_safe_integer_rejects_the_range() {
        let max = MAX_SAFE_INTEGER;
        for range in [
            format!("~1.{max}.0"),
            format!("^{max}.0.0"),
            format!("^0.{max}.0"),
            format!("^0.0.{max}"),
            format!("{max}.x"),
            format!("1.{max}.x"),
            format!(">1.{max}"),
            format!(">{max}"),
            format!("<={max}"),
            format!("1.0.0 - 1.{max}"),
            format!("~1.{max}.0 <1.5.0"),
            format!("~1.{max}.0 || 1.0.0"),
            format!("2.0.0 - 1.{max} || 1.0.0"),
            format!("2.0.0 - {max} || 1.0.0"),
        ] {
            let error = Range::parse(&range).expect_err(&range);
            assert_eq!(
                error.kind(),
                &SemverErrorKind::MaxIntError(max + 1),
                "for {range:?}"
            );
        }
        assert!(Range::parse("2.0.0 - 1.0.0 || 1.0.0").is_ok());
        let loose = Range::parse("1.0.0 || 1.0.0").unwrap();
        for malformed in [
            format!("1.0.0 - 1.{max}.foo || 1.0.0"),
            format!("1.0.0 - 1.{}.foo || 1.0.0", max - 1),
        ] {
            assert_eq!(
                Range::parse(&malformed).unwrap(),
                loose,
                "for {malformed:?}"
            );
        }
    }

    #[test]
    fn a_range_at_max_safe_integer_round_trips() {
        let max = MAX_SAFE_INTEGER;
        for range in [
            format!("~{max}.0.0"),
            format!("^{}.0.0", max - 1),
            format!(">={max}.0.0"),
            format!("<{max}.0.0"),
        ] {
            let parsed = Range::parse(&range).unwrap();
            assert_eq!(
                Range::parse(parsed.to_string()).unwrap(),
                parsed,
                "for {range:?}"
            );
        }
    }
}

#[cfg(test)]
mod ranges {
    use super::*;

    #[test]
    fn one() {
        let r = BoundSet::new(
            Bound::Lower(Predicate::Including((1, 2, 0).into())),
            Bound::Upper(Predicate::Excluding((3, 3, 4).into())),
        )
        .unwrap();

        assert_eq!(r.to_string(), ">=1.2.0 <3.3.4")
    }
}

// https://github.com/npm/node-semver/blob/main/test/ranges/min-version.js
#[cfg(test)]
mod min_version_tests {
    use super::*;

    #[test]
    fn test() {
        // [range, minimum]
        let tests = vec![
            // Stars
            ("*", Some("0.0.0")),
            ("* || >=2", Some("0.0.0")),
            (">=2 || *", Some("0.0.0")),
            (">2 || *", Some("0.0.0")),
            // equal
            ("1.0.0", Some("1.0.0")),
            ("1.0", Some("1.0.0")),
            ("1.0.x", Some("1.0.0")),
            ("1.0.*", Some("1.0.0")),
            ("1", Some("1.0.0")),
            ("1.x.x", Some("1.0.0")),
            ("1.x.x", Some("1.0.0")),
            ("1.*.x", Some("1.0.0")),
            ("1.x.*", Some("1.0.0")),
            ("1.x", Some("1.0.0")),
            ("1.*", Some("1.0.0")),
            ("=1.0.0", Some("1.0.0")),
            // Tilde
            ("~1.1.1", Some("1.1.1")),
            ("~1.1.1-beta", Some("1.1.1-beta")),
            ("~1.1.1 || >=2", Some("1.1.1")),
            // Carot
            ("^1.1.1", Some("1.1.1")),
            ("^1.1.1-beta", Some("1.1.1-beta")),
            ("^1.1.1 || >=2", Some("1.1.1")),
            ("^2.16.2 ^2.16", Some("2.16.2")),
            // "-" operator
            ("1.1.1 - 1.8.0", Some("1.1.1")),
            ("1.1 - 1.8.0", Some("1.1.0")),
            // Less / less or equal
            ("<2", Some("0.0.0")),
            ("<0.0.0-beta", Some("0.0.0-0")),
            ("<0.0.1-beta", Some("0.0.0")),
            ("<2 || >4", Some("0.0.0")),
            (">4 || <2", Some("0.0.0")),
            ("<=2 || >=4", Some("0.0.0")),
            (">=4 || <=2", Some("0.0.0")),
            ("<0.0.0-beta >0.0.0-alpha", Some("0.0.0-alpha.0")),
            (">0.0.0-alpha <0.0.0-beta", Some("0.0.0-alpha.0")),
            // Greater than or equal
            (">=1.1.1 <2 || >=2.2.2 <3", Some("1.1.1")),
            (">=2.2.2 <3 || >=1.1.1 <2", Some("1.1.1")),
            // Greater than but not equal
            (">1.0.0", Some("1.0.1")),
            (">1.0.0-0", Some("1.0.0-0.0")),
            (">1.0.0-beta", Some("1.0.0-beta.0")),
            (">2 || >1.0.0", Some("1.0.1")),
            (">2 || >1.0.0-0", Some("1.0.0-0.0")),
            (">2 || >1.0.0-beta", Some("1.0.0-beta.0")),
            // An alternative that admits no version offers no candidate
            (">*", None),
            ("<*", None),
            (">* || 1.0.0", Some("1.0.0")),
            ("<* || 1.0.0", Some("1.0.0")),
            ("<0.0.0 || 1.0.0", Some("1.0.0")),
            // Impossible range
            // TODO: this seems to parse as ">=5.0.0||<3.0.0" which is different from node.
            // (">4 <3", None),
        ];

        for (range, version) in tests {
            let parsed_range = Range::parse(range).unwrap();
            let parsed_version = version.map(|v| Version::parse(v).unwrap());
            assert_eq!(
                parsed_range.min_version(),
                parsed_version,
                "expected min_version of {:?} to be {:?}",
                range,
                version
            );
        }
    }
}

#[cfg(test)]
mod merged_intersection {
    use super::*;

    fn v(range: &str) -> Range {
        range.parse().unwrap()
    }

    fn intersect_without_merging(left: &Range, right: &Range) -> Option<Range> {
        let sets: Vec<BoundSet> = left
            .0
            .iter()
            .flat_map(|lefty| {
                right
                    .0
                    .iter()
                    .filter_map(move |righty| lefty.intersect_admitted(righty))
            })
            .collect();
        if sets.is_empty() {
            None
        } else {
            Some(Range(sets))
        }
    }

    #[test]
    fn overlapping_alternatives_merge() {
        let merged = v(">=1.0.0 <2.0.0 || >=1.5.0 <3.0.0")
            .intersect(&Range::any())
            .unwrap();
        assert_eq!(merged.to_string(), ">=1.0.0 <3.0.0");
    }

    #[test]
    fn caret_upper_bounds_do_not_block_a_merge() {
        let merged = v("^1.2.0 || >=1.5.0 <3.0.0-0")
            .intersect(&Range::any())
            .unwrap();
        assert_eq!(merged.to_string(), ">=1.2.0 <3.0.0-0");
    }

    #[test]
    fn a_bound_that_admits_prereleases_is_not_merged_away() {
        let range = v(">=1.0.0 <1.9.0-rc.2 || >=1.5.0 <3.0.0");
        let intersection = range.intersect(&Range::any()).unwrap();
        assert_eq!(intersection.to_string(), range.to_string());
        assert!(intersection.satisfies(&"1.9.0-rc.1".parse().unwrap()));
    }

    #[test]
    fn disjoint_alternatives_keep_their_order() {
        let range = v("^3.0.0 || ^1.0.0");
        let intersection = range.intersect(&Range::any()).unwrap();
        assert_eq!(intersection.to_string(), range.to_string());
    }

    #[test]
    fn a_chain_of_overlapping_unions_stays_small() {
        let mut acc = Range::any();
        for patch in 0..64 {
            let next = v(&format!(">=1.0.{patch} <3.0.0 || >=1.5.{patch} <4.0.0"));
            acc = acc.intersect(&next).unwrap();
            assert!(acc.0.len() <= 2, "step {}: {}", patch, acc);
        }
        assert_eq!(acc.to_string(), ">=1.0.63 <4.0.0");
    }

    /// xorshift64, so the property test needs no dependency and is
    /// reproducible.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    const PRERELEASES: [&str; 5] = ["", "-0", "-alpha", "-alpha.1", "-beta"];

    fn version_strings() -> Vec<String> {
        let mut versions = Vec::new();
        for major in 0..4 {
            for minor in 0..3 {
                for patch in 0..3 {
                    for pre in PRERELEASES {
                        versions.push(format!("{major}.{minor}.{patch}{pre}"));
                    }
                }
            }
        }
        versions
    }

    fn random_alternative(rng: &mut Rng, versions: &[String]) -> String {
        let a = &versions[rng.below(versions.len())];
        let b = &versions[rng.below(versions.len())];
        match rng.below(9) {
            0 => format!(">={a} <{b}"),
            1 => format!(">{a} <={b}"),
            2 => format!("^{a}"),
            3 => format!("~{a}"),
            4 => a.clone(),
            5 => format!(">={a}"),
            6 => format!("<{b}"),
            7 => format!("{a} - {b}"),
            _ => format!(">={a} <={b}"),
        }
    }

    fn random_range(rng: &mut Rng, versions: &[String]) -> Option<Range> {
        let count = 1 + rng.below(4);
        let alternatives: Vec<String> = (0..count)
            .map(|_| random_alternative(rng, versions))
            .collect();
        Range::parse(alternatives.join(" || ")).ok()
    }

    /// Merging never changes which versions an intersection accepts.
    #[test]
    fn merging_accepts_exactly_the_versions_pairing_does() {
        let versions = version_strings();
        let parsed: Vec<Version> = versions.iter().map(|s| s.parse().unwrap()).collect();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut checked = 0;
        for _ in 0..20_000 {
            let steps = 2 + rng.below(3);
            let ranges: Vec<Range> = (0..steps)
                .filter_map(|_| random_range(&mut rng, &versions))
                .collect();
            if ranges.len() < 2 {
                continue;
            }
            let mut expected = Some(ranges[0].clone());
            let mut actual = Some(ranges[0].clone());
            for range in &ranges[1..] {
                expected = expected.and_then(|acc| intersect_without_merging(&acc, range));
                actual = actual.and_then(|acc| acc.intersect(range));
            }
            let description = ranges
                .iter()
                .map(Range::to_string)
                .collect::<Vec<_>>()
                .join(" ∩ ");
            assert_eq!(expected.is_some(), actual.is_some(), "{description}");
            if let (Some(expected), Some(actual)) = (expected, actual) {
                for version in &parsed {
                    assert_eq!(
                        expected.satisfies(version),
                        actual.satisfies(version),
                        "{version} against {description}: {expected} vs {actual}",
                    );
                }
                checked += 1;
            }
        }
        assert!(
            checked > 5_000,
            "only {} chains had an intersection",
            checked
        );
    }
}
