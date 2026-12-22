//! The prover: finds a proof for kernel.rs, or values that show the condition to be wrong.
//!
//! Not trusted. It keeps the same facts as the checker and goes through the cases of each "or". When a case turns out not to
//! need its own part of the "or", its proof holds for all of them, and the rest is skipped. What made a case fail is kept as
//! a lemma ("these facts are never true together"), so that no other case has to find it out again. (As in "GRASP", 1996.)

use crate::bigint::Int;
use crate::kernel::Proof;
use crate::logic::{Condition, Formula, Kind, Lin, Var};
use crate::simplex::{Rat, Simplex, Sum};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::time::{Duration, Instant};

pub enum Answer {
    Proven(Proof),
    /// Values for all variables that make the facts true and the goal false.
    Wrong(Vec<Int>),
    GaveUp,
}

/// How much may still be done. Work is counted and not timed, so that a slow or busy computer gives the same answer as a fast
/// one. The time is there only for a computer that is very much slower.
#[derive(Clone, Copy, Debug)]
pub struct Effort {
    /// About a tenth of a calculation with a fraction, or one look at a small fact.
    pub work: u64,
    pub until: Instant,
}

impl Effort {
    pub fn new(work: u64, time: Duration) -> Effort {
        Effort { work, until: Instant::now() + time }
    }

    pub fn over(&self) -> bool {
        self.work == 0 || Instant::now() > self.until
    }

    /// Do something with a part of this, and take off what it used.
    pub fn part<T>(&mut self, most: Effort, f: impl FnOnce(&mut Effort) -> T) -> T {
        let mut part = Effort { work: self.work.min(most.work), until: self.until.min(most.until) };
        let before = part.work;
        let out = f(&mut part);
        self.work -= before - part.work;
        out
    }
}

/// Cases inside cases, and lemmas. Far more than useful proofs have, and few enough for the stack that lib.rs gives.
const DEEPEST: usize = 50_000;

enum Stop {
    Model(Vec<Int>),
    Late,
    /// Leave all cases: a lemma settles one comparison or yes/no variable, or it is time to try something else.
    Again,
}

/// A formula that occurs once in the list of them, so that two places with the same one know about each other.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Node {
    True,
    /// This column of the simplex is at most this number.
    Le(usize, Int),
    Bool(Var),
    /// An "or" is the opposite of an "and" of opposites.
    And(Vec<Lit>),
}

/// A formula, and whether it is taken as it is or as its opposite.
type Lit = (usize, bool);

fn opposite((n, yes): Lit) -> Lit {
    (n, !yes)
}

/// A proof in which facts have a number that is never used again. `Prover::proof` makes the checker's proof from it.
enum Step {
    Absurd(usize),
    Clash(usize, usize),
    Sum(Sum),
    Split(usize, Vec<Branch>),
    Case(Lit, Vec<Branch>),
    /// This lemma says that it cannot be.
    Known(usize),
}

/// The number of the first fact that was added, and what followed.
type Branch = (usize, Step);

struct Fact {
    lit: Lit,
    /// False when it is there only in the case that is looked at now.
    always: bool,
    lemma: Option<usize>,
}

/// These facts are never true together.
struct Lemma {
    /// The number of the lemma as a fact.
    id: usize,
    never: Vec<usize>,
    why: Step,
}

/// A proof, and the facts of the open cases that it uses.
type Found = (Step, BTreeSet<usize>);

type Form = BTreeMap<Var, Int>;

/// How many lemmas the search looks at, to begin with.
const ROOM: usize = 250;

/// How many cuts may be inside each other before variables with few values go first, and what few is.
const CUTS: usize = 100;
const FEW: i128 = 1000;

/// How many sums `common` looks at for one "or".
const MOST_SUMS: usize = 40;

/// How many of those sums it adds to each other (None: do not look ahead), and how many contradictions the search may meet
/// after that.
const TRIES: [(Option<usize>, usize); 3] = [(None, 100), (Some(0), 1000), (Some(12), usize::MAX)];

/// Without the common factor, and starting with a positive one. Also returns what it was divided by.
fn primitive(f: Form) -> (Form, Int) {
    let g = f.values().fold(Int::ZERO, |g, c| g.gcd(c)).max(Int::ONE);
    let by = if f.values().next().is_some_and(|c| c.signum() < 0) { -&g } else { g };
    (f.iter().map(|(v, c)| (*v, c.div_floor(&by))).collect(), by)
}

/// The lowest and the highest value of a sum, as far as there is one.
#[derive(Clone)]
struct Ends {
    low: Option<Int>,
    high: Option<Int>,
}

impl Ends {
    fn of(s: &mut Simplex, form: &Form) -> Ends {
        let less = form.iter().map(|(v, c)| (*v, -c)).collect();
        Ends { low: s.highest(&less).map(|r| -&r.n.div_floor(&r.d)), high: s.highest(form).map(|r| r.n.div_floor(&r.d)) }
    }

    fn only(&self) -> Option<&Int> {
        self.low.as_ref().filter(|_| self.low == self.high)
    }

    /// Of all parts together.
    fn all(parts: &[Ends]) -> Ends {
        let end = |of: fn(&Ends) -> &Option<Int>| parts.iter().map(|e| of(e).clone()).collect::<Option<Vec<_>>>();
        Ends { low: end(|e| &e.low).and_then(|all| all.into_iter().min()), high: end(|e| &e.high).and_then(|all| all.into_iter().max()) }
    }

    fn times(self, by: &Int) -> Ends {
        let (low, high) = (self.low.map(|n| &n * by), self.high.map(|n| &n * by));
        if by.signum() < 0 { Ends { low: high, high: low } } else { Ends { low, high } }
    }

    /// Without the ends that, times `by`, are no better than those of `a` and `b` together.
    fn better(self, by: &Int, a: Ends, b: Ends) -> Ends {
        let known = Ends { low: a.low.zip(b.low).map(|(a, b)| &a + &b), high: a.high.zip(b.high).map(|(a, b)| &a + &b) };
        let mine = self.clone().times(by);
        let low = known.low.is_none_or(|k| mine.low.is_some_and(|n| n > k));
        let high = known.high.is_none_or(|k| mine.high.is_some_and(|n| n < k));
        let (low, high) = if by.signum() < 0 { (high, low) } else { (low, high) };
        Ends { low: self.low.filter(|_| low), high: self.high.filter(|_| high) }
    }

    fn at_most_0(&self, form: &Form, out: &mut Vec<Lin>) {
        out.extend(self.low.as_ref().map(|n| Lin::num(n.clone()).sub(&Lin { terms: form.clone(), k: Int::ZERO })));
        out.extend(self.high.as_ref().map(|n| Lin { terms: form.clone(), k: -n }));
    }
}

struct Prover<'a> {
    condition: &'a Condition,
    nodes: Vec<Node>,
    index: HashMap<Node, usize>,
    /// How many contradictions there were when this "or" was last needed for one.
    needed: Vec<usize>,
    /// The part of this "or" that was found true last.
    settler: Vec<usize>,
    /// The formulas of the question and those made from them, without the lemmas.
    shown: Vec<usize>,
    /// For those: what is clear about each now, and whether it is true for the values found.
    clear: Vec<Option<bool>>,
    now: Vec<bool>,
    contradictions: usize,
    facts: Vec<Fact>,
    lemmas: Vec<Lemma>,
    /// The lemmas that the search looks at, as facts, and how many of them there may be.
    useful: Vec<usize>,
    room: usize,
    /// How many of the lemmas `settle` has seen.
    settled: usize,
    /// With this many contradictions, the search stops to try something else.
    enough: usize,
    /// The "or"s among the facts that hold now, without lemmas.
    ors: Vec<usize>,
    /// For yes/no variables and "or"s: whether they hold now, and the fact that says so.
    held: Vec<Option<(bool, usize)>>,
    trail: Vec<usize>,
    simplex: Simplex,
    /// `Simplex::work` counts up to the work that is allowed.
    limit: Effort,
    depth: usize,
    /// How many cuts the case that is looked at now is inside of.
    cuts: usize,
}

impl Prover<'_> {
    fn node(&mut self, n: Node) -> usize {
        if let Some(i) = self.index.get(&n) {
            return *i;
        }
        self.index.insert(n.clone(), self.nodes.len());
        self.shown.push(self.nodes.len());
        self.new_node(n)
    }

    fn new_node(&mut self, n: Node) -> usize {
        self.nodes.push(n);
        self.needed.push(0);
        self.settler.push(0);
        self.held.push(None);
        self.clear.push(None);
        self.now.push(false);
        self.nodes.len() - 1
    }

    /// The sum is at most 0. Whole numbers let "2x + 4y <= 7" be read as "x + 2y <= 3".
    fn at_most_0(&mut self, e: &Lin) -> Lit {
        let g = e.terms.values().fold(Int::ZERO, |g, c| g.gcd(c)).max(Int::ONE);
        let turned = e.terms.values().next().is_some_and(|c| c.signum() < 0);
        let by = if turned { -&g } else { g.clone() };
        let c = self.simplex.column(&e.terms.iter().map(|(v, c)| (*v, c.div_floor(&by))).collect());
        let k = e.k.div_ceil(&g);
        if turned { (self.node(Node::Le(c, &k - &Int::ONE)), false) } else { (self.node(Node::Le(c, -&k)), true) }
    }

    fn lit(&mut self, f: &Formula, yes: bool) -> Lit {
        let (n, is) = match f {
            Formula::True => (self.node(Node::True), true),
            Formula::False => (self.node(Node::True), false),
            Formula::Le(e) => self.at_most_0(e),
            Formula::Bool(v) => (self.node(Node::Bool(*v)), true),
            Formula::Not(g) => self.lit(g, false),
            Formula::And(fs) | Formula::Or(fs) => {
                let and = matches!(f, Formula::And(_));
                let parts = fs.iter().map(|g| self.lit(g, and)).collect();
                (self.node(Node::And(parts)), and)
            }
        };
        (n, is == yes)
    }

    fn formula(&self, (n, yes): Lit) -> Formula {
        let f = match &self.nodes[n] {
            Node::True => Formula::True,
            Node::Le(c, n) => Formula::Le(Lin { terms: self.simplex.form(*c).clone(), k: -n }),
            Node::Bool(v) => Formula::Bool(*v),
            Node::And(parts) => Formula::And(parts.iter().map(|p| self.formula(*p)).collect()),
        };
        if yes { f } else { Formula::Not(Box::new(f)) }
    }

    /// The parts of an "or".
    fn parts(&self, or: usize) -> Vec<Lit> {
        let Node::And(parts) = &self.nodes[self.facts[or].lit.0] else { unreachable!() };
        parts.iter().map(|p| opposite(*p)).collect()
    }

    /// The facts that the checker's list gets from this.
    fn flat(&self, lit: Lit, out: &mut Vec<Lit>) {
        match &self.nodes[lit.0] {
            Node::True if lit.1 => {}
            Node::And(parts) if lit.1 => parts.iter().for_each(|p| self.flat(*p, out)),
            _ => out.push(lit),
        }
    }

    fn size(&self, lit: Lit) -> usize {
        let mut all = Vec::new();
        self.flat(lit, &mut all);
        all.len()
    }

    fn add(&mut self, lit: Lit, always: bool) -> Option<Step> {
        let mut all = Vec::new();
        self.flat(lit, &mut all);
        let first = self.facts.len();
        self.simplex.work += all.len() as u64 * 10;
        self.facts.extend(all.into_iter().map(|lit| Fact { lit, always, lemma: None }));
        (first..self.facts.len()).find_map(|id| self.hold(id))
    }

    fn hold(&mut self, id: usize) -> Option<Step> {
        let (n, yes) = self.facts[id].lit;
        match &self.nodes[n] {
            Node::True => return Some(Step::Absurd(id)),
            Node::Le(c, most) => {
                let limit = if yes { most.clone() } else { most + &Int::ONE };
                return self.simplex.require(*c, yes, limit, id).map(Step::Sum);
            }
            Node::And(_) => self.ors.push(id),
            Node::Bool(_) => {}
        }
        match self.held[n] {
            Some((is, why)) if is != yes => return Some(Step::Clash(why, id)),
            Some(_) => {}
            None => {
                self.held[n] = Some((yes, id));
                self.trail.push(n);
            }
        }
        None
    }

    /// The proof when there already is a contradiction, or else what `then` finds.
    fn close(&mut self, contradiction: Option<Step>, then: impl FnOnce(&mut Self) -> Result<Found, Stop>) -> Result<Found, Stop> {
        let Some(step) = contradiction else {
            if self.depth == DEEPEST {
                return Err(Stop::Late);
            }
            self.depth += 1;
            let r = then(self);
            self.depth -= 1;
            return r;
        };
        self.contradictions += 1;
        let all = match &step {
            Step::Absurd(i) => vec![*i],
            Step::Clash(i, j) => vec![*i, *j],
            Step::Sum(parts) => parts.iter().map(|p| p.0).collect(),
            _ => unreachable!("not a contradiction by itself"),
        };
        Ok((step, all.into_iter().filter(|i| !self.facts[*i].always).collect()))
    }

    /// The case that `lit` is true. Also says whether the proof needs that; if not, it holds without it.
    fn case(&mut self, lit: Lit, learn: bool, then: impl FnOnce(&mut Self) -> Result<Found, Stop>) -> Result<(Branch, BTreeSet<usize>, bool), Stop> {
        let (first, ors, trail, limits) = (self.facts.len(), self.ors.len(), self.trail.len(), self.simplex.mark());
        let contradiction = self.add(lit, false);
        let last = self.facts.len();
        let found = self.close(contradiction, then);
        self.ors.truncate(ors);
        self.simplex.back_to(limits);
        for n in self.trail.drain(trail..) {
            self.held[n] = None;
        }
        let (mut step, mut core) = found?;
        let needs = core.range(first..last).next().is_some();
        if learn && needs && matches!(step, Step::Split(..) | Step::Case(..)) && self.lemmas.len() < DEEPEST {
            step = self.learn(step, &core)?;
        }
        core.retain(|i| !(first..last).contains(i));
        Ok(((first, step), core, needs))
    }

    fn learn(&mut self, why: Step, core: &BTreeSet<usize>) -> Result<Step, Stop> {
        let never: Vec<usize> = core.iter().copied().collect();
        let lits: Vec<Lit> = never.iter().map(|i| self.facts[*i].lit).collect();
        let settled = lits.len() == 1 && !matches!(self.nodes[lits[0].0], Node::And(_));
        let lit = if settled { opposite(lits[0]) } else { (self.new_node(Node::And(lits)), false) };
        self.lemmas.push(Lemma { id: self.facts.len(), never, why });
        self.facts.push(Fact { lit, always: true, lemma: Some(self.lemmas.len() - 1) });
        if settled {
            return Err(Stop::Again);
        }
        self.useful.push(self.facts.len() - 1);
        if self.useful.len() > self.room {
            // Looking at all of them would cost more and more. Short ones say the most; of the others, keep those needed last.
            let (short, mut long): (Vec<usize>, Vec<usize>) = self.useful.iter().partition(|i| self.lemmas[self.facts[**i].lemma.unwrap()].never.len() <= 2);
            long.sort_by_key(|i| (usize::MAX - self.needed[self.facts[*i].lit.0], usize::MAX - i));
            long.truncate(self.room / 2);
            self.useful = short;
            self.useful.extend(long);
            self.useful.sort();
            self.room = (self.room + self.room / 50).max(self.useful.len() * 2);
        }
        Ok(Step::Known(self.lemmas.len() - 1))
    }

    /// Most questions are easy. When this one is not, find out what follows from each "or" and search again with that known:
    /// first without sums of two sums, which take longer to look for.
    fn start(&mut self) -> Result<Found, Stop> {
        for (paired, limit) in TRIES {
            if let Some(paired) = paired {
                if let Some(found) = self.look_ahead(paired)? {
                    return Ok(found);
                }
            }
            self.enough = self.contradictions.saturating_add(limit);
            while self.contradictions < self.enough {
                match self.search() {
                    Err(Stop::Again) => if let Some(found) = self.settle() { return Ok(found) },
                    r => return r,
                }
            }
        }
        Err(Stop::Late)
    }

    /// Prove what `common` suggests. Returns a proof of the whole question when that already gives one.
    fn look_ahead(&mut self, paired: usize) -> Result<Option<Found>, Stop> {
        self.enough = usize::MAX;
        // The "or"s, also those inside others. Parts have lower numbers than what they are in.
        let mut inside: BTreeSet<Lit> = self.facts.iter().filter(|f| f.always && f.lemma.is_none()).map(|f| f.lit).collect();
        let mut open: Vec<Lit> = inside.iter().copied().collect();
        while let Some((n, yes)) = open.pop() {
            if let Node::And(parts) = &self.nodes[n] {
                open.extend(parts.iter().map(|p| (p.0, p.1 == yes)).filter(|p| inside.insert(*p)));
            }
        }
        inside.retain(|(n, yes)| !yes && matches!(self.nodes[*n], Node::And(_)));
        let mut follows: HashMap<usize, Vec<Lin>> = HashMap::new();
        for (n, _) in inside {
            if self.late() {
                return Err(Stop::Late);
            }
            let (all, work) = self.common(n, &follows, paired);
            self.simplex.work += work;
            for e in &all {
                let no = opposite(self.at_most_0(e));
                if self.known(no) == Some(false) {
                    continue;
                }
                let prove = |s: &mut Self, or: usize| s.case(no, true, |s| s.split(or, false)).map(|(b, core, _)| (b.1, core));
                let r = match self.held[n] {
                    Some((false, or)) => prove(self, or).map(|_| ()),
                    _ => self.case((n, false), false, |s| { let or = s.facts.len() - 1; prove(s, or) }).map(|_| ()),
                };
                match r {
                    Err(Stop::Again) | Ok(()) => {}
                    Err(stop) => return Err(stop),
                }
                if let Some(found) = self.settle() {
                    return Ok(Some(found));
                }
            }
            follows.insert(n, all);
        }
        Ok(None)
    }

    /// Take the new lemmas that settle something as facts. Only outside all cases.
    fn settle(&mut self) -> Option<Found> {
        while self.settled < self.lemmas.len() {
            let id = self.lemmas[self.settled].id;
            self.settled += 1;
            if !matches!(self.nodes[self.facts[id].lit.0], Node::And(_)) {
                if let Some(step) = self.hold(id) {
                    return self.close(Some(step), |_| unreachable!()).ok();
                }
            }
        }
        None
    }

    /// What is already clear about a formula that is not an "and".
    fn known(&self, (n, yes): Lit) -> Option<bool> {
        match &self.nodes[n] {
            Node::True => Some(true),
            Node::Le(c, most) => self.simplex.quick(*c, most),
            _ => self.held[n].map(|h| h.0),
        }.map(|is| is == yes)
    }

    fn late(&self) -> bool {
        self.simplex.work >= self.limit.work || Instant::now() > self.limit.until
    }

    fn search(&mut self) -> Result<Found, Stop> {
        if self.contradictions >= self.enough {
            return Err(Stop::Again);
        }
        let limit = self.limit;
        self.simplex.work += self.shown.len() as u64 * 4 + self.useful.len() as u64;
        let found = self.simplex.solve(&|work| work >= limit.work || Instant::now() > limit.until).map_err(|_| Stop::Late)?;
        if let Some(sum) = found {
            return self.close(Some(Step::Sum(sum)), |_| unreachable!());
        }
        let values: Vec<Rat> = (0..self.condition.vars.len()).map(|v| match self.condition.vars[v] {
            Kind::Num(..) => self.simplex.value(v),
            Kind::Bool => Rat::whole(&Int::from(self.index.get(&Node::Bool(v)).and_then(|n| self.held[*n]).is_some_and(|h| h.0) as i128)),
        }).collect();
        let whole = values.iter().all(Rat::is_whole);
        let model: Vec<Int> = values.iter().map(|r| r.n.clone()).collect();

        // Parts come before what they are in.
        for i in 0..self.shown.len() {
            let n = self.shown[i];
            let mut is = self.known((n, true));
            let (clear, now) = (&self.clear, &self.now);
            if let Node::And(parts) = &self.nodes[n] {
                // What the parts say comes first: in a case that cannot be, the "and" may be held false with all parts true.
                if parts.iter().any(|(p, yes)| clear[*p].is_some_and(|x| x != *yes)) {
                    is = Some(false);
                } else if parts.iter().all(|(p, _)| clear[*p].is_some()) {
                    is = Some(true);
                }
            }
            let now = whole && match &self.nodes[n] {
                Node::True => true,
                Node::Le(c, most) => self.simplex.form(*c).iter().fold(Int::ZERO, |n, (v, by)| &n + &(by * &model[*v])) <= *most,
                Node::Bool(v) => !model[*v].is_zero(),
                Node::And(parts) => parts.iter().all(|(p, yes)| now[*p] == *yes),
            };
            (self.clear[n], self.now[n]) = (is, now);
        }
        let clear = &self.clear;

        // The "or" with the fewest parts that can still be true, and of those the one that was needed last, or else the last
        // one: that is closest to the goal. When no part can be true, the one that is inside the others: then each step has a
        // smaller one to look at, and this ends. With one part left there is nothing to choose, so it is always taken; with
        // more it can wait while the values found make it true.
        let mut best: Option<((usize, usize), usize)> = None;
        for i in self.ors.iter().copied().chain(self.useful.iter().copied()) {
            let n = self.facts[i].lit.0;
            let Node::And(parts) = &self.nodes[n] else { continue };
            // Often the part that made it true last time still does.
            let settles = |(p, yes): &Lit| clear[*p] == Some(!*yes);
            if parts.get(self.settler[n]).is_some_and(settles) {
                continue;
            }
            if let Some(k) = parts.iter().position(settles) {
                self.settler[n] = k;
                continue;
            }
            let open = parts.iter().filter(|(p, _)| clear[*p].is_none()).count();
            if open > 1 && whole && !parts.iter().all(|(p, yes)| self.now[*p] == *yes) {
                continue;
            }
            let rank = (open, if open == 0 { n } else { usize::MAX - self.needed[n] });
            if best.is_none_or(|(b, _)| rank <= b) {
                best = Some((rank, i));
            }
        }
        match best {
            Some(((open, _), i)) => self.split(i, open > 1),
            None if whole => Err(Stop::Model(model)),
            None => self.cut(&values),
        }
    }

    fn split(&mut self, i: usize, learn: bool) -> Result<Found, Stop> {
        let (mut branches, mut core) = (Vec::new(), BTreeSet::new());
        for part in self.parts(i) {
            let (branch, c, needs) = self.case(part, learn, Self::search)?;
            if !needs {
                return Ok((branch.1, c));
            }
            branches.push(branch);
            core.extend(c);
        }
        self.needed[self.facts[i].lit.0] = self.contradictions;
        if !self.facts[i].always {
            core.insert(i);
        }
        Ok((Step::Split(i, branches), core))
    }

    /// The values found are not whole. Choose a sum, and look at both sides of a value of it.
    ///
    /// Best is a sum that must be whole and is not. But inside each other those can grow, and with large factors they move the
    /// values found by tiny steps, without end. Then the variables with few values, such as the rest of a division, go first.
    fn cut(&mut self, values: &[Rat]) -> Result<Found, Stop> {
        let (tight, fixed) = self.simplex.tight();
        let (small, large) = (Int::from(1 << 20), Int::from(1 << 80));
        let mut work = 0;
        let mut choice = if self.cuts < CUTS { whole_sum(&tight, &small, &mut work) } else { None };
        // From sums with only one value: both sides are impossible, so this cannot go on.
        choice = choice.or_else(|| whole_sum(&tight[..fixed], &large, &mut work)).or_else(|| self.few_values(values)).or_else(|| whole_sum(&tight, &large, &mut work));
        self.simplex.work += work;
        let (form, at) = choice.unwrap_or_else(|| {
            let v = values.iter().position(|r| !r.is_whole()).unwrap();
            (Form::from([(v, Int::ONE)]), values[v].n.div_floor(&values[v].d))
        });
        let lit = self.at_most_0(&Lin { terms: form, k: -&at });
        let (mut branches, mut core) = (Vec::new(), BTreeSet::new());
        for side in [lit, opposite(lit)] {
            self.cuts += 1;
            let r = self.case(side, true, Self::search);
            self.cuts -= 1;
            let (branch, c, needs) = r?;
            if !needs {
                return Ok((branch.1, c));
            }
            branches.push(branch);
            core.extend(c);
        }
        Ok((Step::Case(lit, branches), core))
    }

    /// The variable with the fewest values left, if that is not many, and a place to divide them.
    fn few_values(&self, values: &[Rat]) -> Option<(Form, Int)> {
        let mut best: Option<(Int, Form, Int)> = None;
        for (v, value) in values.iter().enumerate() {
            let form = Form::from([(v, Int::ONE)]);
            let (Some(low), Some(high)) = self.simplex.limits(&form) else { continue };
            let more = &high - &low;
            if more.is_zero() || more > Int::from(FEW) || best.as_ref().is_some_and(|b| b.0 <= more) {
                continue;
            }
            let at = value.n.div_floor(&value.d).min(&high - &Int::ONE);
            best = Some((more, form, at));
        }
        best.map(|(_, form, at)| (form, at))
    }

    /// What follows from an "or" whichever part is true: sums that are at most 0. After `if c { t = t + 1; }` that is "t did
    /// not go down" and "t went up by at most 1". Without these, many `if`s in a row would mean trying all combinations.
    ///
    /// Also returns the work. Looks at the variables that more than one part speaks about, the sums in which the parts compare them, and sums of two
    /// of those, and how far each can go in every part. Only suggestions: each gets a proof.
    fn common(&self, or: usize, follows: &HashMap<usize, Vec<Lin>>, paired: usize) -> (Vec<Lin>, u64) {
        let Node::And(parts) = &self.nodes[or] else { unreachable!() };
        let mut work = 0;
        let mut possible: Vec<Simplex> = Vec::new();
        let mut forms: Vec<Form> = Vec::new();
        let mut seen: BTreeMap<Var, usize> = BTreeMap::new();
        for part in parts {
            let (mut all, mut limits) = (Vec::new(), Vec::new());
            self.flat(opposite(*part), &mut all);
            let mut fails = false;
            for (n, yes) in all {
                match &self.nodes[n] {
                    Node::True => fails = true,
                    Node::Bool(_) => {}
                    Node::Le(c, most) => limits.push((self.simplex.form(*c), yes, if yes { most.clone() } else { most + &Int::ONE })),
                    Node::And(_) => limits.extend(follows.get(&n).into_iter().flatten().map(|e| (&e.terms, true, -&e.k))),
                }
            }
            let vars: BTreeSet<Var> = limits.iter().flat_map(|l| l.0.keys().copied()).collect();
            let mut s = Simplex::default();
            fails |= limits.iter().any(|(form, high, n)| { let c = s.column(form); s.require(c, *high, n.clone(), 0).is_some() });
            for v in &vars {
                let form = Form::from([(*v, Int::ONE)]);
                let c = s.column(&form);
                let (low, high) = self.simplex.limits(&form);
                fails |= low.is_some_and(|n| s.require(c, false, n, 0).is_some()) || high.is_some_and(|n| s.require(c, true, n, 0).is_some());
            }
            // A part that cannot be true says nothing about the others.
            if fails || !matches!(s.solve(&|_| false), Ok(None)) {
                work += s.work;
                continue;
            }
            forms.extend(limits.iter().map(|l| l.0.clone()));
            vars.into_iter().for_each(|v| *seen.entry(v).or_default() += 1);
            possible.push(s);
        }
        let shared = |v: &Var| seen[v] > 1 || possible.len() == 1;
        forms.retain(|f| f.keys().all(shared));
        forms.extend(seen.keys().filter(|v| shared(v)).map(|v| Form::from([(*v, Int::ONE)])));
        let mut known: BTreeSet<Form> = BTreeSet::new();
        forms = forms.into_iter().map(|f| primitive(f).0).filter(|f| !f.is_empty() && known.insert(f.clone())).collect();
        // shortcut: a very large "or" gets less help, because looking costs more than it brings.
        forms.truncate(MOST_SUMS);

        let mut out = Vec::new();
        let mut ends: Vec<Vec<Ends>> = forms.iter().map(|f| possible.iter_mut().map(|s| Ends::of(s, f)).collect()).collect();
        for (f, e) in forms.iter().zip(&ends) {
            Ends::all(e).at_most_0(f, &mut out);
        }
        let mut i = 1;
        while i < forms.len().min(paired) {
            for j in 0..i {
                let mut pairs = vec![(Int::ONE, Int::ONE), (Int::ONE, Int::from(-1))];
                // With one value in each of two parts, there is a sum of the two that is the same in both.
                if let [a, b, ..] = &ends[i][..] {
                    if let [Some(a), Some(b), Some(c), Some(d)] = [a.only(), b.only(), ends[j][0].only(), ends[j][1].only()] {
                        pairs = vec![(d - c, a - b)];
                    }
                }
                for (x, y) in pairs {
                    if x.is_zero() || y.is_zero() {
                        continue;
                    }
                    let sum = Lin { terms: forms[i].clone(), k: Int::ZERO }.times(&x).plus(&y, &Lin { terms: forms[j].clone(), k: Int::ZERO }).terms;
                    let (form, by) = primitive(sum);
                    if form.is_empty() || !known.insert(form.clone()) {
                        continue;
                    }
                    let all: Vec<Ends> = possible.iter_mut().map(|s| Ends::of(s, &form)).collect();
                    // Only what does not already follow from the two.
                    let (one, two) = (Ends::all(&ends[i]).times(&x), Ends::all(&ends[j]).times(&y));
                    let new = Ends::all(&all).better(&by, one, two);
                    if new.low.is_some() || new.high.is_some() {
                        new.at_most_0(&form, &mut out);
                        forms.push(form);
                        ends.push(all);
                    }
                }
            }
            i += 1;
        }
        (out, work + possible.iter().map(|s| s.work).sum::<u64>())
    }

    /// The checker's proof. Only lemmas that are used go into it, in front of the rest.
    fn proof(&self, last: &Step) -> Proof {
        let mut used = vec![false; self.lemmas.len()];
        self.uses(last, &mut used);
        for i in (0..used.len()).rev() {
            if used[i] {
                self.uses(&self.lemmas[i].why, &mut used);
            }
        }
        // The place on the checker's list of each fact. The first ones are the same there.
        let mut at: Vec<usize> = (0..self.facts.len()).collect();
        let mut len = self.facts.iter().position(|f| !f.always || f.lemma.is_some()).unwrap_or(self.facts.len());
        let mut before = Vec::new();
        for (l, _) in self.lemmas.iter().zip(used).filter(|(_, u)| *u) {
            l.never.iter().enumerate().for_each(|(k, i)| at[*i] = len + k);
            before.push((self.formula(self.facts[l.id].lit), self.write(&l.why, len + l.never.len(), &mut at)));
            at[l.id] = len;
            len += 1;
        }
        let last = self.write(last, len, &mut at);
        before.into_iter().rev().fold(last, |p, (f, why)| Proof::Case(f, Box::new((p, why))))
    }

    fn uses(&self, step: &Step, used: &mut [bool]) {
        let mut fact = |i: usize| if let Some(l) = self.facts[i].lemma { used[l] = true };
        match step {
            Step::Absurd(i) => fact(*i),
            Step::Clash(i, j) => { fact(*i); fact(*j) }
            Step::Sum(parts) => parts.iter().for_each(|p| fact(p.0)),
            Step::Known(l) => used[*l] = true,
            Step::Split(i, branches) => {
                fact(*i);
                branches.iter().for_each(|b| self.uses(&b.1, used));
            }
            Step::Case(_, branches) => branches.iter().for_each(|b| self.uses(&b.1, used)),
        }
    }

    /// `len` is how long the checker's list is at this step.
    fn write(&self, step: &Step, len: usize, at: &mut [usize]) -> Proof {
        let mut branch = |lit: Lit, (first, step): &Branch| {
            let size = self.size(lit);
            (0..size).for_each(|k| at[first + k] = len + k);
            self.write(step, len + size, at)
        };
        match step {
            Step::Split(i, branches) => {
                let proofs = self.parts(*i).into_iter().zip(branches).map(|(p, b)| branch(p, b)).collect();
                Proof::Split(at[*i], proofs)
            }
            Step::Case(lit, branches) => {
                let yes = branch(*lit, &branches[0]);
                Proof::Case(self.formula(*lit), Box::new((yes, branch(opposite(*lit), &branches[1]))))
            }
            Step::Absurd(i) => Proof::Absurd(at[*i]),
            Step::Clash(i, j) => Proof::Clash(at[*i], at[*j]),
            Step::Sum(parts) => Proof::Sum(parts.iter().map(|(i, by)| (at[*i], by.clone())).collect()),
            Step::Known(l) => {
                let Lemma { id, never, .. } = &self.lemmas[*l];
                Proof::Split(at[*id], never.iter().map(|i| {
                    let lit = self.facts[*i].lit;
                    self.against(lit, at[*i], len, len + self.size(opposite(lit)))
                }).collect())
            }
        }
    }

    /// `lit` and its opposite cannot both be true. Their facts start at `yes` and `no`.
    fn against(&self, lit: Lit, yes: usize, no: usize, len: usize) -> Proof {
        match &self.nodes[lit.0] {
            Node::True => Proof::Absurd(if lit.1 { no } else { yes }),
            Node::Le(..) => Proof::Sum(vec![(yes, Int::ONE), (no, Int::ONE)]),
            Node::Bool(_) => Proof::Clash(yes, no),
            Node::And(_) if !lit.1 => self.against(opposite(lit), no, yes, len),
            Node::And(parts) => {
                let mut from = yes;
                Proof::Split(no, parts.iter().map(|p| {
                    let start = from;
                    from += self.size(*p);
                    self.against(*p, start, len, len + self.size(opposite(*p)))
                }).collect())
            }
        }
    }
}

/// Do these equations rule out whole numbers? Then some sum of variables is whole for whole variables, but the equations
/// give it a value between `at` and `at + 1`. Returns that sum and `at`, unless it has a factor of `limit` or more. (As in
/// "Cuts from proofs", 2009.)
///
/// Column steps turn the equations into a triangle; `basis` undoes them, so its rows are the sums that are solved for.
fn whole_sum(equations: &[(Form, Int)], limit: &Int, work: &mut u64) -> Option<(Form, Int)> {
    let vars: Vec<Var> = equations.iter().flat_map(|(f, _)| f.keys().copied()).collect::<BTreeSet<_>>().into_iter().collect();
    let n = vars.len();
    let mut a: Vec<Vec<Int>> = equations.iter().map(|(f, _)| vars.iter().map(|v| f.get(v).cloned().unwrap_or(Int::ZERO)).collect()).collect();
    let mut basis: Vec<Vec<Int>> = (0..n).map(|i| (0..n).map(|j| Int::from((i == j) as i128)).collect()).collect();
    let mut solved: Vec<Int> = Vec::new();
    for i in 0..a.len() {
        // Euclid's algorithm on the columns from i on, until only column i is left in this row.
        loop {
            let j = (i..n).filter(|j| !a[i][*j].is_zero()).min_by_key(|j| a[i][*j].abs())?;
            for row in a.iter_mut() {
                row.swap(i, j);
            }
            basis.swap(i, j);
            let mut left = false;
            for j in i + 1..n {
                let q = a[i][j].div_floor(&a[i][i]);
                if q.is_zero() {
                    continue;
                }
                *work += (a.len() + n) as u64 * 2;
                for row in a.iter_mut() {
                    row[j] = &row[j] - &(&q * &row[i]);
                }
                for k in 0..n {
                    basis[i][k] = &basis[i][k] + &(&q * &basis[j][k]);
                }
                left |= !a[i][j].is_zero();
            }
            if !left {
                break;
            }
        }
        let rest = (0..i).fold(equations[i].1.clone(), |b, j| &b - &(&a[i][j] * &solved[j]));
        let (q, r) = rest.div_rem(&a[i][i]);
        if !r.is_zero() {
            let sum: Form = vars.iter().copied().zip(basis[i].iter().cloned()).filter(|(_, c)| !c.is_zero()).collect();
            return sum.values().all(|c| c.abs() < *limit).then(|| (sum, rest.div_floor(&a[i][i])));
        }
        solved.push(q);
    }
    None
}

pub fn prove(condition: &Condition, effort: &mut Effort) -> Answer {
    let mut p = Prover {
        condition,
        nodes: Vec::new(),
        index: HashMap::new(),
        needed: Vec::new(),
        settler: Vec::new(),
        shown: Vec::new(),
        clear: Vec::new(),
        now: Vec::new(),
        contradictions: 0,
        facts: Vec::new(),
        lemmas: Vec::new(),
        useful: Vec::new(),
        room: ROOM,
        settled: 0,
        enough: 0,
        ors: Vec::new(),
        held: Vec::new(),
        trail: Vec::new(),
        simplex: Simplex::default(),
        limit: *effort,
        depth: 0,
        cuts: 0,
    };
    let mut start = Vec::new();
    for (v, kind) in condition.vars.iter().enumerate() {
        if let Kind::Num(lo, hi) = kind {
            start.push(p.at_most_0(&Lin::num(lo.clone()).sub(&Lin::var(v))));
            start.push(p.at_most_0(&Lin::var(v).sub(&Lin::num(hi.clone()))));
        }
    }
    start.extend(condition.facts.iter().map(|f| p.lit(f, true)));
    start.push(p.lit(&condition.goal, false));
    let mut contradiction = None;
    for lit in start {
        // Also after a contradiction, so that the first facts have the same places as on the checker's list.
        let found = p.add(lit, true);
        contradiction = contradiction.or(found);
    }
    p.simplex.work += p.shown.len() as u64 * 10;
    let found = p.close(contradiction, Prover::start);
    effort.work = effort.work.saturating_sub(p.simplex.work);
    match found {
        Ok((step, _)) => Answer::Proven(p.proof(&step)),
        Err(Stop::Model(m)) => Answer::Wrong(m),
        Err(_) => Answer::GaveUp,
    }
}
