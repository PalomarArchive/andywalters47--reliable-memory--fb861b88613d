module

public import Gacs.Paper.Frontier.Count
public import Mine.ShoreCore
public import Mine.TracesCalm
public import Mine.TracesDoom
public import Mine.WideGoal
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! What a member beside a long empty pitch leaves behind, wherever the centre of its colony lies.

In prose. Let the pitch y be empty of members of O during ten billion dwells, and suppose that in that time no pitch of
the strip of 74 behind y is born from its front, that is from the neighbour nearer to y. Then the family argument of §17
(oldest root first; loads rise toward y; every member of the frontmost family is exposed or beside a higher load, is
marked, gives no more births and dies from the front) works without its sector premise, which asked for a centre 200 or
more pitches behind y. Its tariff is below ten billion dwells, so no member of O is left within 32 pitches of y.
A birth from the front needs a donor in front of an empty pitch. So it never happens in a run without holes
(`past_solid`), and by the direction rule never more than 21 pitches in front of the centre (`narrow_outer`).
What stays open is a run with a hole near the centre that is refilled from our side (`narrow_refill`). -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q R : ℕ} {j : Bool}

/-- `RimTests` with the sector replaced by: no pitch of the strip is born from its front, and none of the members behind y
is an end cell on the side of y. -/
structure NarrowStrip (A : Scene s S D) (o y : ℤ) (j : Bool) (a b : Time) (R : ℕ) : Prop where
  behind : ∀ i < R, ∀ t u v, t ≤ b → ¬Taken A ((ray s y j).place i) (startRim s a) t o u v (!j)
  inner : ∀ i ≤ 120, 0 < i → ∀ t, belonging A o ((ray s y j).place i) t →
    ¬endCell (!j) (atCell A ⟨(ray s y j).place i,t⟩).toHead
  first : a ≤ b
  span : b ≤ a+11000000000*s.high
  columns : ∀ i ≤ 120, Column A ((ray s y j).place i) a b
  see : ∀ i ≤ 120, ∀ t ∈ Set.Icc a b, viewed A ((ray s y j).place i) t
  older : ∀ i ≤ 120, ∀ t ∈ Set.Icc (a+2*s.high) b,
    let x := (ray s y j).place i
    Twelve.colony x (atCell A ⟨x,t⟩).toHead = o →
    ¬Mature (atCell A ⟨x,t⟩) (15000000*s.Q)

namespace NarrowStrip

section
variable (w : NarrowStrip A o y j a b R)
include w

/-- All charged lower steps lie in the attribution reserve. -/
theorem short : b ≤ a+reachSpan s := by
  refine w.span.trans (add_le_add_right ?_ _)
  unfold reachSpan
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (by have := Frontier.reach_modulus s; omega : 11000000000 ≤ 10000000*s.Q)

/-- Delete an initial part of the switch test without
affecting level or side information. -/
theorem scan (h : i ≤ 120) (t' : t ≤ b) :
    Column A ((ray s y j).place i) (startRim s a) t := by
  have d := (w.columns i h).short t'
  have e : a ≤ startRim s a := le_self_add
  exact {d with ready := d.ready.trans e, check := fun _ h => d.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => d.other side _ ⟨e.trans h.1,h.2⟩}

/-- The charge on every unbroken interval is monotone. -/
theorem nonrise (d : ClearClock p q) :
    Cooling p (ray s y j) (startRim s a) b 120 := by
  intro i h u v t g stop f alive
  have c := w.columns i h
  have l := (warmRim s a).1.trans t
  have k := w.see i h u ⟨le_self_add.trans l.le,g.trans stop⟩
  rw [← c.high] at l
  exact c.held_nonrise d l g stop f alive k w.short

/-- Each actual site k lies k pitches inward, and the motion
from k to k+1 always has the same physical direction. -/
theorem back :
    Gap15.near A ((ray s y j).place i) j = (ray s y j).place (i+1) := by
  unfold Gap15.near
  rw [(w.columns 0 (by decide)).width]
  cases j <;> simp [ray,Ten.shift,sign] <;> ring

/-- The neighbor toward the disputed end has the preceding
index, for either physical orientation. -/
theorem aheadAt :
    Gap15.near A ((ray s y j).place (i+1)) (!j) = (ray s y j).place i := by
  rw [← w.back]
  exact back_site _ _ _
end

/-- Every birth in the strip comes from behind. -/
theorem fromInside {k : Bool} (w : NarrowStrip A o y j a b R) (cnt : i < R)
    (_ : Protocol p) (done : t ≤ b)
    (birth : Taken A ((ray s y j).place i) (startRim s a) t o u v k) : k = j := by
  by_contra no
  have back : k = !j := by cases k <;> cases j <;> first | rfl | exact (no rfl).elim
  subst k
  exact w.behind i cnt t u v done birth

section
variable (w : NarrowStrip A o y j a b R) (d : Protocol p) (clk : ClearClock p Boundary.clearDelay)
include w d clk

/-- The delayed assignment cannot clear the cost on any
grant made after the start of this short accounting interval. -/
theorem debit (cnt : i ≤ 120) (done : t ≤ b)
    (e : Taken A ((ray s y j).place i) (startRim s a) t o u v j) :
    levelAt p (ray s y j) i t = levelAt p (ray s y j) (i+1) u+1 := by
  have late : a < v := (le_self_add.trans_lt e.first).trans e.prior
  have price := e.price (w.scan cnt done) d clk
  have no : t < v+(Boundary.clearDelay:Time)*s.low :=
    (done.trans w.span).trans_lt (add_lt_add late (beforeRelease s))
  rw [w.back] at price
  exact price.resolve_right no.not_ge

/-- Construct the complete ancestry in this orientation.
The induction is paid by the load, starting at most one
healing span inward. No choice of globally aligned rows is
used, only the last interruption on the observed column. -/
theorem origin (orders : germOrders A) {n : ℕ}
    (cap : i+n ≤ min R 75) (first : startRim s a < t) (done : t ≤ b)
    (cost : levelAt p (ray s y j) i t ≤ n)
    (mem : belonging A o ((ray s y j).place i) t) :
    ∃ k, Heir p (ray s y j) o (startRim s a) i t k := by
  induction n generalizing i t with
  | _ =>
    by_cases intact : Column.unbroken A ((ray s y j).place i) (startRim s a) t
    · exact ⟨i,.old first mem intact⟩
    have cnt : i ≤ 120 := by omega
    have scan := w.scan cnt done
    have lim : t ≤ startRim s a + attribSpan s :=
      (done.trans w.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full s)))
    obtain ⟨u,v,k,birth⟩ := scan.broken d.table orders (within_J lim) (by
      have prior := d.table.budget.cover
      unfold lossJ at prior
      omega) mem intact
    have charge : 1 ≤ levelAt p (ray s y j) i t := by
      have late : a < v := (le_self_add.trans_lt birth.first).trans birth.prior
      have no : t < v+(Boundary.clearDelay:Time)*s.low :=
        (done.trans w.span).trans_lt (add_lt_add late (beforeRelease s))
      have new := (birth.price scan d clk).resolve_right no.not_ge
      unfold levelAt;rw [new];omega
    obtain rfl := w.fromInside (by omega) d done birth
    have fixed := birth.fixed
    have price := w.debit d clk cnt done fixed
    have parent := fixed.parent d.table scan
    rw [w.back] at parent
    first
    | omega
    | rename_i n ih
      obtain ⟨q,h⟩ := ih (i:=i+1) (by omega) fixed.first
        (fixed.prior.le.trans (fixed.latest.trans done)) (by omega) parent
      exact ⟨q,.child fixed rfl intact price h⟩

/-- A prior observation of a real directed family does not need a
second span of clean grant directions beyond the initial payer. -/
theorem before_heir (orders : germOrders A)
    (later : Heir p (ray s y j) o (startRim s a) i t q)
    (cap : q ≤ min R 75) (first : startRim s a < u) (prior : u ≤ t) (done : t ≤ b)
    (mem : belonging A o ((ray s y j).place i) u) :
    ∃ m, Heir p (ray s y j) o (startRim s a) i u m := by
  induction later generalizing u with
  | old _ _ whole =>
    exact ⟨_,.old first mem (fun v hv => whole v ⟨hv.1,hv.2.trans prior⟩)⟩
  | @child i q t r e ent fix _ _ prev ih =>
    by_cases intact : Column.unbroken A ((ray s y j).place i) (startRim s a) u
    · exact ⟨_,.old first mem intact⟩
    have low := prev.distance.1
    have cnt : i < R := by omega
    have scan := w.scan (by omega : i ≤ 120) (prior.trans done)
    have lim : u ≤ startRim s a + attribSpan s :=
      ((prior.trans done).trans w.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full s)))
    obtain ⟨k,l,side,birth⟩ := scan.broken d.table orders (within_J lim) (by
      have step := d.table.budget.cover
      unfold lossJ at step
      omega) mem intact
    obtain rfl := w.fromInside cnt d (prior.trans done) birth
    have bf := birth.fixed
    have toParent : issuedOn A ((ray s y side).place i) (startRim s a) o (ray s y side).side l ≤ r := by
      rcases bf.ordered d ent prior with eq|early
      · rw [eq,fix]
      exact bf.prior.le.trans early
    have parent := bf.parent d.table scan
    rw [w.back] at parent
    obtain ⟨m,h⟩ := ih cap bf.first toParent (ent.prior.le.trans (ent.latest.trans done)) parent
    exact ⟨m,.child bf rfl intact (w.debit d clk (by omega) (prior.trans done) bf) h⟩

/-- When a member in front is still present as well, the preceding
argument applies to its parent at the actual earlier read. -/
theorem prior_strip (orders : germOrders A)
    (later : Heir p (ray s y j) o (startRim s a) (i+1) t q)
    (cap : q ≤ min R 75) (done : t ≤ b)
    (mem : belonging A o ((ray s y j).place i) t) :
    ∃ m, Heir p (ray s y j) o (startRim s a) i t m := by
  by_cases intact : Column.unbroken A ((ray s y j).place i) (startRim s a) t
  · exact ⟨_,.old later.current.1 mem intact⟩
  have low := later.distance.1
  have cnt : i < R := by omega
  have scan := w.scan (by omega : i ≤ 120) done
  have lim : t ≤ startRim s a + attribSpan s :=
    (done.trans w.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full s)))
  obtain ⟨k,l,side,birth⟩ := scan.broken d.table orders (within_J lim) (by
    have step := d.table.budget.cover
    unfold lossJ at step
    omega) mem intact
  obtain rfl := w.fromInside cnt d done birth
  have bf := birth.fixed
  have parent := bf.parent d.table scan
  rw [w.back] at parent
  obtain ⟨m,h⟩ := w.before_heir d clk orders later cap bf.first (bf.prior.le.trans bf.latest) done parent
  exact ⟨m,.child bf rfl intact (w.debit d clk (by omega) done bf) h⟩

end

section
variable (w : NarrowStrip A o y j a b R) (d : Protocol p)
include w d

/-- Each surviving initial column at late dates has always
been a member since the accounting warm-up. An older occupant
of another kind would be forced into the excluded age range. -/
theorem oldMember (cnt : i ≤ 120)
    (early : beginRim s a ≤ u) (past : u ≤ t) (done : t ≤ b)
    (member : belonging A o ((ray s y j).place i) t)
    (whole : Column.unbroken A ((ray s y j).place i) (startRim s a) t) :
    belonging A o ((ray s y j).place i) u := by
  let x := (ray s y j).place i
  have h := initial_segment (w.scan cnt done) d.table whole member
    ((warmRim s a).2.trans_le early) past
  have col := w.columns i cnt
  have before := ((warmRim s a).1.trans (geared s a)).trans_le early
  have au := le_self_add.trans before.le
  have seen := w.see i cnt u ⟨au,past.trans done⟩
  have seen' := w.see i cnt t ⟨au.trans past,done⟩
  rw [← col.high] at before
  by_cases mem : (atCell A ⟨x,u⟩).kind = .member
  · exact (h.current col d.table before done seen' seen mem).1
  obtain ⟨hold⟩ := h.history col before done seen w.short
  have old := hold.old d.table mem member.2
  exact (w.older i cnt u ⟨(geared s a).le.trans early,past.trans done⟩
    (h.colony col d.table before done seen')
    ⟨h.2.2 _ ⟨le_rfl,past⟩,mem,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim

/-- At a queried coordinate the present grant line either
already stretched back through the whole interval, or a real
inward member in the same class was eligible less than an upper
dwell before a new activation in that interval. -/
theorem priorOrGift (clock : ClearClock p Boundary.clearDelay) (k : i ≤ 75)
    (early : beginRim s a ≤ u) (upto : t ≤ b)
    (c : Heir p (ray s y j) o (startRim s a) i t q) :
    family p (ray s y j) o (startRim s a) i q u t ∨
    ∃ v, v < t ∧ u < v+s.high ∧
      Heir p (ray s y j) o (startRim s a) (i+1) v q ∧
      (p.repair (A.h ((ray s y j).place (i+1)) v)).decaying = false := by
  have cnt : i ≤ 120 := by omega
  cases c with
  | old date mem whole =>
    exact Or.inl (fun z h => .old ((geared s a).trans_le (early.trans h.1))
      (w.oldMember d cnt (early.trans h.1) h.2 upto mem whole)
      (fun t r => whole t ⟨r.1,r.2.trans h.2⟩))
  | @child _ q _ v z e fix broken price prev =>
    rcases lt_or_ge u z with l|l
    · have moved := (e.grant.issued (e.kept z ⟨le_rfl,e.latest⟩).2 d.heal).2.2.1
      rw [show (ray s y j).side = j from rfl,w.back] at moved
      have ready := e.early
      rw [(w.columns i cnt).high] at ready
      exact Or.inr ⟨v,e.prior.trans_le e.latest,l.trans ready,prev,moved.2.2.2.2.1⟩
    left
    intro f h
    have age := l.trans h.1
    have piece := e.earlier age h.2
    have intact : ¬Column.unbroken A ((ray s y j).place i) (startRim s a) f := by
      intro same
      apply broken
      intro m r g
      rcases le_total m f with ht|ht
      · exact same m ⟨r.1,ht⟩ g
      rw [(e.kept m ⟨age.trans ht,r.2⟩).2]
      trivial
    refine .child piece fix intact ?_ prev
    exact w.debit d clock cnt (h.2.trans upto) piece
end

/-- No time comparison across a cut is required for a member
which actually has a sibling in this interior direction. -/
theorem outer (w : NarrowStrip A o y j a b R) (law : Table A)
    (cnt : i+1 ≤ 75) (start : beginRim s a ≤ t) (done : t ≤ b)
    (act : belonging A o ((ray s y j).place (i+1)) t)
    (bond : siblings (atCell A ⟨(ray s y j).place (i+1),t⟩)
      (atCell A ⟨(ray s y j).place i,t⟩) (!j)) :
    belonging A o ((ray s y j).place i) t := by
  let r := ray s y j
  have hot := (geared s a).trans_le start
  have late := (warmRim s a).1.trans hot
  have real (n : ℕ) (l : n ≤ 120) (live : (atCell A ⟨r.place n,t⟩).kind.live) :
      Twelve.legal (atCell A ⟨r.place n,t⟩).toHead :=
    (w.columns n l).legal law (by rw [(w.columns n l).high]; exact late) live
      (w.see n l _ ⟨le_self_add.trans late.le,done⟩)
  have adj := real _ (by omega) bond.1
  have peer := real _ (by omega) bond.2.1
  have edge := w.inner _ (by omega) (Nat.succ_pos _) _ act
  have eq := (same_colony bond).mpr edge
  have pos : r.place i = neighborSite s (r.place (i+1)) (!j) := by
    have x := w.aheadAt (i:=i)
    rw [Gap15.near,(w.columns 0 (by decide)).width] at x
    refine x.symm.trans ?_
    cases j <;> simp [Ten.shift,neighborSite,sign,sub_eq_add_neg,r]
  have aligned : Twelve.colony (r.place i) (atCell A ⟨r.place i,t⟩).toHead = o := by
    refine Eq.trans ?_ (((placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony (r.place (i+1)) _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right
    (w.older _ (by omega) t ⟨hot.le,done⟩ aligned)
  exact ⟨((placed _ _ peer).1 good).symm.trans aligned,good⟩


section
variable (w : NarrowStrip A o y j a b R) (d : Protocol p)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
include w d clk orders

/-- The physical branch on an interior member of the first
surviving class. Every sibling ahead must itself belong to
that class, and the real 14.22 input sees its greater load. -/
theorem leastClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ min R 75)
    (warm : beginRim s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q) :
    anyExposed (rimRead p (ray s y j) (i+1) t) ∨
    (Heir p (ray s y j) o (startRim s a) i t q ∧
      Fourteen.higher (rimRead p (ray s y j) (i+1) t)) := by
  have at₀ := here.current.2
  have h := here.distance.1.trans (limit.trans (min_le_right _ _))
  have start := warm.trans now.1
  have eligible := w.inner _ (by omega) (Nat.succ_pos i) _ at₀
  rcases pressure_or_bond p at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.prior_strip d clk orders here limit now.2 act
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise clk) here same (by omega) now.2).resolve_left
    (fun lt => clear _ lt _ _ now.1 now.2 same)
  subst m
  refine Or.inr ⟨same,!j,fun q => eligible (by
    have h := q.2
    rwa [show ((rimRead p (ray s y j) (i+1) t).center).toHead =
      (atCell A ⟨(ray s y j).place (i+1),t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (p.actor _)] at h),?_⟩
  unfold rimRead
  rw [read]
  exact high
end

section
variable (w : NarrowStrip A o y j a b R)
include w

/-- The entire life used in the service estimate comes from
the grant class. Thus the ordinary table applies throughout. -/
theorem service (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (k : i ≤ 75) (warm : beginRim s a ≤ u) (done : t ≤ b)
    (h : family p (ray s y j) o (startRim s a) i q u t) :
    ServiceArc p ((ray s y j).place i) u t := by
  have bound : i ≤ 120 := by omega
  have col := w.columns i bound
  exact ⟨col.ground,col.high,law,clk.active,fun z d => (h z d).current.2.2,
    fun z d => w.see i bound z
      ⟨(show a ≤ beginRim s a from le_self_add).trans (warm.trans d.1),d.2.trans done⟩⟩

variable (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include d law clk orders

/-- Start with the inward root. Each outward grant must be
made before the giver has been marked, and the child in
turn is marked within one additional service interval.
The disputed coordinate itself is not required to mark. -/
theorem markedClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ min R 75)
    (warm : beginRim s a ≤ u) (done : t ≤ b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime s (n+1) ≤ t) :
    (p.repair (A.h ((ray s y j).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.distance.1.trans (limit.trans (min_le_right _ _))
    have allowance := (markStep s u _).trans late
    have step (d : Time) (_cost : u+d+s.high+3200007*s.high ≤ t) :
        family p (ray s y j) o (startRim s a) (i+1) q (u+d+s.high) t ∨
        ∃ v, v < t ∧ u+d+s.high < v+s.high ∧
          Heir p (ray s y j) o (startRim s a) (i+1+1) v q ∧
          (p.repair (A.h ((ray s y j).place (i+1+1)) v)).decaying = false :=
      w.priorOrGift ‹Protocol p› clk cnt ((warm.trans le_self_add).trans le_self_add) done here
    rcases step _ allowance with run|raised
    · apply (w.service law clk cnt ((warm.trans le_self_add).trans le_self_add)
        done run).marked _ allowance
      intro z h
      have now : z ∈ Set.Icc u b :=
        ⟨(le_self_add.trans le_self_add).trans h.1,h.2.trans done⟩
      exact (w.leastClass d clk orders clear limit warm now (run _ h)).imp_right And.right
    obtain ⟨v,early,long,prior,open'⟩ := raised
    have time := (lt_of_add_lt_add_right long).le
    first
    | have := prior.distance.1; omega
    | rename_i ih
      exact False.elim <| Bool.false_ne_true (open'.symm.trans
        (ih (early.le.trans done) prior (by omega) time))
end

section
variable (w : NarrowStrip A o y j a b R)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- After all the permitted marking intervals, a remaining
member has been there continuously since the indicated date.
There can be no later replacement from the same root. -/
theorem settledClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ min R 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (done : t ≤ b) (here : Heir p (ray s y j) o (startRim s a) i t q) :
    family p (ray s y j) o (startRim s a) i q v t := by
  have paid : beginRim s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift d clk (here.distance.1.trans (limit.trans (min_le_right _ _))) paid done here).resolve_right ?_
  rintro ⟨z,late,reach,older,notYet⟩
  have now : u+markTime s q ≤ z :=
    le_of_add_le_add_right ((le_self_add.trans ((markStep s u q).trans cut)).trans reach.le)
  have width := older.distance.1
  have ready := (add_le_add_right (markMono s (show q-(i+1)+1 ≤ q by omega)) u).trans now
  exact Bool.false_ne_true (notYet.symm.trans
    (w.markedClass d law clk orders clear limit warm (late.le.trans done) older
      (show i+1+(q-(i+1)) = q by omega) ready))

/-- An absence after the grant deadline propagates one
coordinate per marked Die budget toward the center.
Exposure follows from absence on the outward side alone. -/
theorem recedes (clear : gone p (ray s y j) o a b u q) (limit : q ≤ min R 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬belonging A o y v)
    (late : v+killTime s i ≤ t) (done : t ≤ b) :
    ¬Heir p (ray s y j) o (startRim s a) i t q := by
  have uv := (le_self_add.trans cut : u ≤ v)
  induction i generalizing t with
  | zero =>
    intro h
    have g := w.settledClass d law clk orders clear limit warm cut done h
    have act := (g v ⟨le_rfl,le_self_add.trans late⟩).current.2
    exact miss (by simpa [ray] using act)
  | succ i ih =>
    intro h
    have pos := h.distance.1
    have g := w.settledClass d law clk orders clear limit warm cut done h
    rw [killStep] at late
    have sub : v ≤ v+killTime s i := le_self_add
    apply (w.service law clk (pos.trans (limit.trans (min_le_right _ _))) ((warm.trans uv).trans sub) done
      (q:=q) (fun z k => g z ⟨sub.trans k.1,k.2⟩)).dies _ _ late
    · intro z h
      have time : u+markTime s (q-(i+1)+1) ≤ z :=
        (add_le_add_right (markMono s (by omega : q-(i+1)+1 ≤ q+1)) _).trans
          (cut.trans (sub.trans h.1))
      exact w.markedClass d law clk orders clear limit warm (h.2.trans done)
        (g z ⟨sub.trans h.1,h.2⟩) (by omega : i+1+(q-(i+1)) = q) time
    intro z k
    have zz := sub.trans k.1
    have seen := w.leastClass d clk orders clear limit warm
      ⟨uv.trans zz,k.2.trans done⟩ (g z ⟨zz,k.2⟩)
    exact seen.resolve_right (fun l => ih k.1 (k.2.trans done) l.1)

/-- A whole root class is permanently absent by its price,
regardless of any reoccupation by a more distant root. -/
theorem extinct (clear : gone p (ray s y j) o a b u q) (limit : q ≤ min R 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬belonging A o y v) :
    gone p (ray s y j) o a b (v+killTime s q) (q+1) := by
  intro m less i t past done h
  rcases (Nat.le_of_lt_succ less).lt_or_eq with l|l
  · exact clear _ l i t (le_self_add.trans (cut.trans (le_self_add.trans past))) done h
  subst m
  have time : v+killTime s i ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.distance.1)
      (show 0 ≤ 6000*s.high from zero_le)) _).trans past
  exact w.recedes d law clk orders clear limit warm cut miss time done h
end

section
variable (w : NarrowStrip A o y j a b R)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- Once the marking allowance has passed, a single new
absence forces extinction within this root's Die allowance.
This remains valid if the target later becomes occupied. -/
theorem lastPortion (limit : q ≤ min R 75) :
    volume {z | z ∈ beforeExtinction p (ray s y j) o a b (q+1) ∧
        afterCharge p (ray s y j) o a b q z} ≤ ENNReal.ofReal (killTime s q) := by
  apply priceDiameter
  rintro x ⟨⟨k,_⟩,u,warm,past,paid⟩ z ⟨⟨_,no⟩,_⟩
  by_contra! h
  apply no
  have zz : x.toNNReal+killTime s q ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ (missedTime k).1]
    exact h.le.trans (Real.le_coe_toNNReal z)
  rw [ray_zero] at k
  exact (w.extinct d law clk orders past limit warm paid k.2).restrict zz le_rfl

/-- Every missed date belongs to a class already considered
or to one of the two charged portions for the new class. -/
theorem price (limit : q ≤ min R 75 + 1) :
    volume (beforeExtinction p (ray s y j) o a b q) ≤
      ENNReal.ofReal ((familyPrice q:ℝ)*s.high) := by
  induction q with
  | zero =>
    have e : beforeExtinction p (ray s y j) o a b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t h => h.2 (fun _ k => (Nat.not_lt_zero _ k).elim)
    rw [e,measure_empty]
    exact bot_le
  | succ n ih =>
    let r := ray s y j
    let base := beforeExtinction p r o a b n
    let all := beforeExtinction p r o a b (n+1)
    let M := {z | z ∈ all ∧ gone p r o a b z.toNNReal n ∧ ¬afterCharge p r o a b n z}
    let D := {z | z ∈ all ∧ afterCharge p r o a b n z}
    have cover : all ⊆ base ∪ M ∪ D := by
      intro z e
      by_cases charged : afterCharge p r o a b n z
      · exact Or.inr ⟨e,charged⟩
      by_cases old : gone p r o a b z.toNNReal n
      · exact .inl (.inr ⟨e,old,charged⟩)
      exact .inl (.inl ⟨e.1,old⟩)
    have fee := (measure_union_le base M).trans
      (add_le_add (ih (by omega)) (firstPortion p r o a b n))
    refine (measure_mono cover).trans ((measure_union_le _ D).trans
      ((add_le_add fee (w.lastPortion d law clk orders (by omega : n ≤ min R 75))).trans ?_))
    repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (nextPrice s n)
end

end NarrowStrip

/-- The tariff of §17 for a strip without births from the front. -/
theorem narrow_cost {k : ℕ} (w : NarrowStrip A o y j a b R) (d : Protocol p) (law : p.writes)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A) (limit : k ≤ 32) (funds : k+43 ≤ R)
    (seen : belonging A o ((ray s y j).place k) b) :
    volume (misses A o y a b) ≤ ENNReal.ofReal ((tariff k:ℝ)*s.high) := by
  let n := k+healSpan+1
  have small : n ≤ min R 75 + 1 := by unfold n; rw [show healSpan=43 by decide]; omega
  have span := w.price d law clk orders small
  let X := beforeExtinction p (ray s y j) o a b n
  have sub : misses A o y a b ⊆ X ∪ Set.Ioc (a:ℝ) (beginRim s a:ℝ) := by
    intro z h
    rcases le_or_gt z (beginRim s a:ℝ) with early|late
    · exact .inr ⟨h.1.1,early⟩
    left
    have middle : z ∈ misses A o y (beginRim s a) b := ⟨⟨late,h.1.2⟩,h.2⟩
    refine ⟨by rwa [ray_zero],?_⟩
    intro all
    have age := missedTime middle
    have young := (geared s a).trans (age.2.1.trans_le age.2.2)
    obtain ⟨q,real⟩ := w.origin d clk orders (n:=healSpan) (by rw [show healSpan=43 by decide]; omega) young le_rfl (load_bound p _) seen
    exact all q (Nat.lt_succ_of_le real.limited) k b age.2.2 le_rfl real
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add_left span _).trans ?_))
  rw [Real.volume_Ioc,beginRim,NNReal.coe_add,add_sub_cancel_left]
  push_cast
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast tariffRoom k limit) (by positivity))

/-- Without births from the front no member is left within 32 pitches of a pitch that was empty for ten billion dwells. -/
theorem narrow_none {k : ℕ} (w : NarrowStrip A o y j a b R) (d : Protocol p) (law : p.writes)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A) (limit : k ≤ 32) (funds : k+43 ≤ R)
    (empty : ∀ t ∈ Set.Icc a b, ¬belonging A o y t)
    (room : a+10000000000*s.high ≤ b) : ¬belonging A o ((ray s y j).place k) b := by
  intro seen
  obtain ⟨t,low,high,here⟩ := member_date (i:=10000000000) (narrow_cost w d law clk orders limit funds seen)
    (by unfold tariff; split <;> decide) (by simpa using room)
  exact empty t ⟨low.le,high.trans (by simpa using room)⟩ here
end
end Gacs.Paper.Seventeen.Locus

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b g t u v w : Time} {i k : ℕ}

/-- A member of a colony within 32 pitches of our end before the strike leaves a trace, wherever the centre is: in the
ten billion dwells before, some pitch of the 120 beyond our end was born from the neighbour nearer to us, and that donor
is at most 21 pitches in front of the centre. -/
theorem Urgent.narrow_refill (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (wide' : if c then 120 ≤ n else n+120 < j.s.Q) (small : m ≤ 32)
    (span : g+10000000000*j.s.high = t) (lo : b ≤ t+90000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) :
    ∃ l : ℕ, l < m+42 ∧ (if c then (n:ℤ)-l ≤ center j.s+21 else center j.s ≤ (n:ℤ)+l+21) ∧ ∃ z u' v',
      z ≤ t ∧ Locus.Taken j.A (O+((n:ℤ)-((l+1:ℕ):ℤ)*sign c)*j.s.B) (startRim j.s g) z O u' v' c ∧
      belonging j.A O (O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B) u' := by
  by_contra none
  have size := q.core.size
  have tb : t ≤ b := by
    rcases safe with early|early
    · exact (le_self_add.trans early).trans q.land.starts
    exact le_of_add_le_add_right (early.trans q.land.room)
  have hi : t ≤ v+60000000*j.s.high := tb.trans (q.land.drySide.le.trans le_self_add)
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have zb : w+299999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have lt : w+299999999997*j.s.high ≤ b := le_self_add.trans zb.le
  have cap : t ≤ w+reachSpan j.s := by
    refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
    rw [eq]
    unfold Locus.reachSpan
    rw [show w+300000000000*j.s.high+20*j.s.high+60000000*j.s.high = w+300060000020*j.s.high by ring]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 300060000020 ≤ 10000000*j.s.Q by omega)
  have calm (l : ℕ) (hl : l ≤ 224) : Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B) w t := by
    have bound : (l:ℤ)*j.s.B ≤ 224*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
    have zero : 0 ≤ (l:ℤ)*j.s.B := mul_nonneg (by simp) scale.le
    have line : O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B = Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c := by
      unfold Nineteen.place; ring
    rw [line]
    refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (hi.trans q.room.le) ?_
    · rw [abs_lt] at near
      have : |Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤
          225*j.s.B := by
        rw [abs_le]
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega
      omega
    exact safe.imp_right .inl
  have pre : ∀ y, 25*|y-Nineteen.place j.s O n| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h y w (w+299999999997*j.s.high) := by
    intro y dist
    refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
    · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))
      rw [abs_sub_comm (Nineteen.place j.s O n)] at this
      omega
    rcases q.land.choice with same|gone
    · exact .inl (zb.le.trans same.le)
    exact .inr (.inl ((add_le_add_left lt _).trans gone.le))
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) (!c)).place l = O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,Nineteen.place,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] <;> ring
  have gt : g ≤ t := le_self_add.trans span.le
  have far : b ≤ g+100000000000*j.s.high := by
    rw [←span] at lo
    exact lo.trans (le_of_eq (by ring))
  have low : w+5000000000*j.s.high ≤ g := by
    refine le_of_add_le_add_right (a:=100000000000*j.s.high) (le_trans ?_ far)
    rw [eq,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have wg : w ≤ g := le_self_add.trans low
  have ready := warm.trans wg
  have seen (l : ℕ) (hl : l ≤ 120) := Quiet.inside (calm l (by omega)) wg le_rfl
  have step (l : ℕ) : Gap15.near j.A (O+((n:ℤ)-((l+1:ℕ):ℤ)*sign c)*j.s.B) c = O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B := by
    change Ten.shift _ c j.s.B = _
    push_cast
    cases c <;> simp [Ten.shift,sign] <;> ring
  have void : ∀ z ∈ Set.Icc g t, ¬belonging j.A O (Nineteen.place j.s O n) z :=
    fun z hz => q.end_apart f diff on near (far.trans (add_le_add_left hz.1 _)) (hz.2.trans tb)
  have tests : NarrowStrip j.A O (Nineteen.place j.s O n) (!c) g t (m+43) := by
    refine ⟨?_,?_,gt,?_,?_,?_,?_⟩
    · intro l hl z u' v' zt birth
      rcases Nat.eq_zero_or_pos l with rfl|one
      · have here := birth.kept v' ⟨le_rfl,birth.latest⟩
        rw [ray_zero] at here
        exact void v' ⟨((le_self_add.trans_lt birth.first).trans birth.prior).le,birth.latest.trans zt⟩ here
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' one
      rw [ray,Bool.not_not] at birth
      have work := j.protocol f
      have col := j.quiet_column (seen (l+1) (by omega)) ready
      have early : g ≤ startRim j.s g := le_self_add
      have scan : Column j.A (O+((n:ℤ)-((l+1:ℕ):ℤ)*sign c)*j.s.B) (startRim j.s g) z :=
        {col.short zt with ready := col.ready.trans early, check := fun _ h => col.check _ ⟨early.trans_lt h.1,h.2.trans zt⟩, other := fun side _ h => col.other side _ ⟨early.trans h.1,h.2.trans zt⟩}
      have parent := birth.parent work.table scan
      have give := (birth.grant.issued (birth.kept v' ⟨le_rfl,birth.latest⟩).2 work.heal).2.2.1.2.2.1
      change directionOK c (j.fields.repair _).toActor.toCell at give
      rw [j.fields.actor] at give
      rw [step] at parent
      have q' : (j.A.F (j.A.h (Gap15.near j.A (O+((n:ℤ)-((l+1:ℕ):ℤ)*sign c)*j.s.B) c) u')).addr.val = (n:ℤ)-(l:ℤ)*sign c := by
        rw [step]
        exact (matchPitch (c:=atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B,u'⟩) rfl parent.1 0 (by ring)).trans (add_zero _)
      refine none ⟨l,by omega,?_,z,u',v',zt,birth,parent⟩
      have center₁ : center (atLevel p.base j.n) = center j.s := rfl
      unfold directionOK towards at give
      rw [q'] at give
      cases c <;> simp [sign,delta,abs_le] at give ⊢ <;> omega
    · intro l hl one z here
      rw [ray] at here ⊢
      have q' : (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B,z⟩).addr.val = (n:ℤ)-(l:ℤ)*sign c :=
        (matchPitch (c:=atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B,z⟩) rfl here.1 0 (by ring)).trans (add_zero _)
      have inside : 0 ≤ (n:ℤ)-(l:ℤ)*sign c ∧ (n:ℤ)-(l:ℤ)*sign c < (j.s.Q:ℤ) := by
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at wide' ⊢ <;> omega
      intro last
      change (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B,z⟩).addr.val % (j.s.Q:ℤ) = endAddr j.s (!(!c)) at last
      rw [q',Int.emod_eq_of_lt inside.1 inside.2] at last
      unfold endAddr at last
      cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at last wide' <;> omega
    · rw [←span]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    · intro l hl
      rw [ray]
      exact j.quiet_column (seen l hl) ready
    · intro l hl z hz
      rw [ray]
      exact j.quiet_see (seen l hl) ready hz.1 hz.2
    intro l hl z hz
    dsimp only
    rw [ray]
    refine j.quiet_old f ((calm l (by omega)).inside le_rfl hz.2) warm (hz.2.trans cap)
      (c:=w+299999999997*j.s.high) ?_ pre on ?_ past ?_ prior
    · unfold Locus.reachSpan
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
    · unfold Nineteen.place
      rw [show O+((n:ℤ)-(l:ℤ)*sign c)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -((l:ℤ)*sign c*j.s.B) by ring,abs_neg,
        abs_mul,abs_mul,show |sign c| = 1 by cases c <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by omega) (by simp)
    refine wait.trans (le_min (low.trans (le_self_add.trans hz.1)) ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact narrow_none tests (j.protocol f) j.writes j.clearClock j.orders small (le_refl _) void span.le (by rwa [ray])
/-- `past_outer` for every centre m+63 or more pitches outside our end. -/
theorem Urgent.narrow_outer (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (far : if c then center j.s+m+63 ≤ (n:ℤ) else (n:ℤ)+m+63 ≤ center j.s) (small : m ≤ 32)
    (span : g+10000000000*j.s.high = t) (lo : b ≤ t+90000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  intro mem
  have size := q.core.size
  have half : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨l,hl,way,_⟩ := q.narrow_refill f init big diff on near
    (by cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) small span lo safe mem
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far way <;> omega


theorem Urgent.narrow_early (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 32) (far : if c then center j.s+m+63 ≤ (n:ℤ) else (n:ℤ)+m+63 ≤ center j.s)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c) : False := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have reach := q.near_lee_dates eq hi
  have ext (l : ℕ) (hl : m ≤ l) : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B))*sign c := by
    intro z s h
    have away := safe z s h
    have more : (m:ℤ)*j.s.B ≤ (l:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) scale.le
    rw [show O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B*sign c by ring] at away
    rw [show O+((n:ℤ)-(l:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(l:ℤ)*j.s.B*sign c by ring]
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega
  have ray (l : ℕ) : (Locus.ray j.s (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c)).place l =
      O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;>
      push_cast <;> ring
  have work := j.protocol f
  have slices (g h : Time) (first : w+5000000000*j.s.high ≤ g) (step : g ≤ h) (done : h ≤ t)
      (short : h ≤ g+11000000000*j.s.high) :
      NarrowStrip j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c) g h 43 := by
    have calm (l : ℕ) (hl : l ≤ 120) : Quiet j.s j.L j.h (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) w t :=
      q.near_lee_quiet f near (by omega) eq hi (ext _ (by omega))
    have start : w ≤ g := le_self_add.trans first
    have ready := warm.trans start
    have seen (l : ℕ) (hl : l ≤ 120) := Quiet.inside (calm l hl) start done
    refine ⟨?_,?_,step,short,?_,?_,?_⟩
    · intro l hl z u' v' zh birth
      rw [ray,Bool.not_not] at birth
      have col := j.quiet_column (seen l (by omega)) ready
      have early : g ≤ startRim j.s g := le_self_add
      have scan : Column j.A (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) (startRim j.s g) z :=
        {col.short zh with ready := col.ready.trans early, check := fun _ h => col.check _ ⟨early.trans_lt h.1,h.2.trans zh⟩, other := fun side _ h => col.other side _ ⟨early.trans h.1,h.2.trans zh⟩}
      have parent := birth.parent work.table scan
      have give := (birth.grant.issued (birth.kept v' ⟨le_rfl,birth.latest⟩).2 work.heal).2.2.1.2.2.1
      change directionOK c (j.fields.repair _).toActor.toCell at give
      rw [j.fields.actor] at give
      have q' : (j.A.F (j.A.h (Gap15.near j.A (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) c) u')).addr.val =
          (n:ℤ)-((m+l:ℕ):ℤ)*sign c+sign c :=
        matchPitch (c:=atCell j.A ⟨Gap15.near j.A (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) c,u'⟩) rfl parent.1 (sign c) (by
          unfold Gap15.near
          change Ten.shift _ c j.s.B = _
          cases c <;> simp [Ten.shift,sign,sub_eq_add_neg])
      have center₁ : center (atLevel p.base j.n) = center j.s := rfl
      unfold directionOK towards at give
      rw [q'] at give
      push_cast at give
      cases c <;> simp [sign,delta,abs_le] at give far <;> omega
    · intro l hl one z here
      rw [ray] at here ⊢
      have q' : (atCell j.A ⟨O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B,z⟩).addr.val = (n:ℤ)-((m+l:ℕ):ℤ)*sign c :=
        (matchPitch (c:=atCell j.A ⟨O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B,z⟩) rfl here.1 0 (by ring)).trans (add_zero _)
      have inside : 0 ≤ (n:ℤ)-((m+l:ℕ):ℤ)*sign c ∧ (n:ℤ)-((m+l:ℕ):ℤ)*sign c < (j.s.Q:ℤ) := by
        push_cast
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
      intro last
      change (atCell j.A ⟨O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B,z⟩).addr.val % (j.s.Q:ℤ) = endAddr j.s (!(!c)) at last
      rw [q',Int.emod_eq_of_lt inside.1 inside.2] at last
      unfold endAddr at last
      push_cast at last
      cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at last far <;> omega
    · intro l hl
      rw [ray]
      exact j.quiet_column (seen l hl) ready
    · intro l hl z hz
      rw [ray]
      exact j.quiet_see (seen l hl) ready hz.1 hz.2
    intro l hl z hz
    dsimp only
    rw [ray]
    refine j.quiet_old f ((calm l hl).inside le_rfl (hz.2.trans done)) warm ((hz.2.trans done).trans reach)
      (c:=w+299999999997*j.s.high) ?_ (q.near_lee_past f near eq) on ?_ past ?_ prior
    · unfold Locus.reachSpan
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
    · unfold Nineteen.place
      rw [show O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -(((m+l:ℕ):ℤ)*sign c*j.s.B) by ring,abs_neg,
        abs_mul,abs_mul,show |sign c| = 1 by cases c <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by omega) (by simp)
    refine wait.trans (le_min (first.trans (le_self_add.trans hz.1)) ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨A,hA⟩ : ∃ A, A = w+295000000000*j.s.high := ⟨_,rfl⟩
  have Ab : A+5000000000*j.s.high = b := by rw [hA,eq]; ring
  have mid : A+4000000000*j.s.high+3*j.s.high ≤ b := by
    rw [←Ab,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have first : w+5000000000*j.s.high ≤ A := (by rw [hA]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have room : A+4000000000*j.s.high ≤ t := (by
      refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ lo)
      rw [←Ab,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have last : t ≤ A+11000000000*j.s.high := (by
      refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
      rw [←Ab,add_assoc,add_assoc,←add_mul,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have tests := slices A t first (le_self_add.trans room) le_rfl last
  obtain ⟨z,zl,zh,early⟩ := member_date (i:=4000000000)
    (narrow_cost tests work j.writes j.clearClock j.orders (Nat.zero_le 32) (le_refl _) (by rwa [ray_zero]))
    (by decide) (by simpa using room)
  replace zh : z ≤ A+4000000000*j.s.high := by simpa using zh
  obtain ⟨g,hg⟩ := exists_add_of_le (show 10000000000*j.s.high ≤ z from
    le_trans (by rw [hA]; exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) zl.le)
  rw [add_comm] at hg
  have zb : z+3*j.s.high ≤ b := (add_le_add_left zh _).trans mid
  refine q.narrow_outer f init big diff on near (by
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) small hg.symm ?_ ?_ early
  · rw [←Ab]
    exact add_le_add zl.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  rcases q.land.choice with same|gone
  · exact .inl (zb.trans same.le)
  exact .inr ((add_le_add_left (le_self_add.trans zb) _).trans gone.le)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w T : Time} {i k n m : ℕ} {x y O : ℤ}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A colony with its centre 77 or more pitches outside our end has no member beyond that end either. -/
theorem slim_lee (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (far : if c then center j.s+77 ≤ (n:ℤ) else (n:ℤ)+77 ≤ center j.s)
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 10*(j.s.B:ℤ)) (lo : b ≤ t+10*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) : ¬belonging j.A O y t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have place : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) =
      if c then e.y else e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := by
    unfold Nineteen.place
    cases c
    · simp only [Bool.false_eq_true,ite_false]
      rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one]; ring
    simp
  have base : Nineteen.place j.s O n = O+(n:ℤ)*j.s.B := rfl
  have spot {y : ℤ} {u : Time} (out : e.Beyond c 0 y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 13*(j.s.B:ℤ)) (own : belonging j.A O y u) :
      ∃ m : ℕ, m ≤ 14 ∧ y = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
    obtain ⟨g,eq⟩ := on_lattice own
    rw [place,base,abs_lt] at near
    rw [place,abs_le] at close
    unfold Beyond at out
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero] at near close out ⊢
    · have a₀ : (n:ℤ) < g+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
      have a₁ : g < (n:ℤ)+15 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
      refine ⟨(g-(n:ℤ)).toNat,by omega,?_⟩
      rw [Int.toNat_of_nonneg (by omega),eq]; ring
    have a₀ : g < (n:ℤ)+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
    have a₁ : (n:ℤ) < g+15 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
    refine ⟨((n:ℤ)-g).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega),eq]; ring
  have deep (y : ℤ) (u : Time) (out : e.Beyond c 2 y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 13*(j.s.B:ℤ)) (l : b ≤ u+10*j.s.high)
      (h : u ≤ v+60000000*j.s.high) : ¬belonging j.A O y u := by
    intro own
    have out₀ : e.Beyond c 0 y := by
      unfold Beyond at out ⊢
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at out ⊢ <;> omega
    obtain ⟨m,m₀,eq⟩ := spot out₀ close own
    rw [eq] at own
    refine q.narrow_early f init big (c:=c) diff on near (m:=m) (by omega) (by
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) own l h ?_
    intro z s hit
    have away := apart z s hit
    rw [←eq]
    unfold Beyond at out
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away out ⊢ <;> omega
  have descend (r : ℤ) (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (more : ∀ y u, e.Beyond c (r+1) y →
      |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ (11+r)*(j.s.B:ℤ) → b ≤ u+10*j.s.high →
      u ≤ v+60000000*j.s.high → ¬belonging j.A O y u) (y : ℤ) (u : Time) (out : e.Beyond c r y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ (10+r)*(j.s.B:ℤ)) (l : b ≤ u+10*j.s.high)
      (h : u ≤ v+60000000*j.s.high) : ¬belonging j.A O y u := by
    intro own
    have r₂ : 0 ≤ r*(j.s.B:ℤ) := mul_nonneg r₀ scale.le
    have r₃ : r*(j.s.B:ℤ) ≤ 1*j.s.B := mul_le_mul_of_nonneg_right r₁ scale.le
    rw [add_mul] at close
    simp only [Beyond,add_mul] at more
    have out₀ : e.Beyond c 0 y := by
      unfold Beyond at out ⊢
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero] at out ⊢ <;> omega
    obtain ⟨m,m₀,eq⟩ := spot out₀ (by omega) own
    obtain ⟨z,zl,zu,par⟩ := q.edge_step f init big (dir:=!c) diff on near clear apart eq out₀ (by omega) (by
        cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega)
      (by
        intro z l h own
        rw [eq] at own
        obtain ⟨w₀,_,eq₀,_⟩ := q.near_absent f init big diff near
        obtain ⟨g,hg⟩ := exists_add_of_le (show 10000000000*j.s.high ≤ z from by
          refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ l)
          rw [eq₀,←add_mul]
          exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
        rw [add_comm] at hg
        refine q.narrow_outer f init big (c:=c) (m:=m) diff on near (by
            cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) (by omega) hg.symm
          (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ?_ own
        rcases q.land.choice with same|gone
        · exact .inl (h.trans same.le)
        exact .inr ((add_le_add_left (le_self_add.trans h) _).trans gone.le)) own l h
    have step : Gap15.near j.A y (!c) = if (!c) then y+j.s.B else y-j.s.B := rfl
    refine more _ z ?_ ?_ zl ((le_self_add.trans zu).trans h) par
    · rw [step]
      unfold Beyond at out
      cases c <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at out ⊢ <;> omega
    rw [step]
    rw [abs_le] at close ⊢
    cases c <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at close ⊢ <;> omega
  refine descend 0 le_rfl (by decide) ?_ y t out (close.trans (by omega)) lo hi
  intro y u out close
  refine descend 1 (by decide) le_rfl ?_ y u (by simpa using out) (close.trans (by omega))
  exact fun y u out close => deep y u (by simpa using out) (close.trans (by omega))
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m : ℕ} {x O : ℤ}
  {r : Rims j.s}

/-- `EndOver` asked only of colonies whose centre is less than 22 pitches inside the reached end or less than 78
outside it. -/
def SlimCore (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ x, member j.A x t →
    (r.L = 0 → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(center j.s+78)*j.s.B →
      Fifteen.baseAt j.A ⟨x,t⟩+(center j.s-22)*j.s.B < e.y →
      ¬(e.y-3*(j.s.B:ℤ) ≤ x ∧ x < e.y+(r.R:ℤ)*j.s.B)) ∧
    (r.R = j.s.Q → Fifteen.baseAt j.A ⟨x,t⟩+(center j.s-77)*j.s.B < e.y+(j.s.Q:ℤ)*j.s.B →
      e.y+((j.s.Q:ℤ)-1)*j.s.B < Fifteen.baseAt j.A ⟨x,t⟩+(center j.s+22)*j.s.B →
      ¬(e.y+(r.L:ℤ)*j.s.B ≤ x ∧ x < e.y+((j.s.Q:ℤ)+3)*j.s.B))

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Left end: a covering colony with its centre away from our end has no member in the opening or within three pitches
beyond our end. -/
theorem short_left (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0) (wide : 22 ≤ r.R) (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (apart : e.Apart true)
    (low : O < e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (side : O+(center j.s+78)*j.s.B ≤ e.y ∨ e.y ≤ O+(center j.s-22)*j.s.B)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x)
    (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : 22*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have clear : ¬e.scar (if true then 0 else j.s.Q-1) :=
    fun h => by have := tight 0 (by omega) (by simpa using h); omega
  have base : Nineteen.place j.s e.y (if true then 0 else j.s.Q-1) = e.y := by simp [Nineteen.place]
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) :
      ¬belonging j.A O y u := by
    rcases side with far|deep
    · have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
      have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
      have n₀ : center j.s+78 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←nc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.slim_lee f init big (c:=true) (n:=n) low.ne' (by omega) ?_ (by simp only [ite_true]; omega) clear apart
        (by simp only [Beyond,ite_true]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, e.y ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < e.y+j.s.B := by
      have rem₀ := Int.emod_nonneg (O-e.y) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (O-e.y) pos
      have split₀ := Int.mul_ediv_add_emod (O-e.y) j.s.B
      have neg : (O-e.y)/j.s.B < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
      refine ⟨(-((O-e.y)/j.s.B)).toNat,?_⟩
      rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
      omega
    have edge : (n:ℤ)+22 ≤ center j.s := by
      have : (n:ℤ)*j.s.B < (center j.s-22+1)*j.s.B := by rw [add_mul]; omega
      have := lt_of_mul_lt_mul_right this pos.le
      omega
    have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign true)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B := by
      simp only [sign,ite_true]; ring
    have spot {y : ℤ} {w : Time} (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) (own : belonging j.A O y w) :
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (e.y-j.s.B ≤ y → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B := by
      obtain ⟨g,eq⟩ := on_lattice own
      have a₀ : 0 < (n:ℤ)-g := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      have a₁ : (n:ℤ)-g < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      refine ⟨((n:ℤ)-g).toNat,by omega,by omega,fun h => ?_,?_⟩
      · have : (n:ℤ)-g < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
        omega
      rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
      omega
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.edge_none f init big (c:=true) low.ne' (by omega) (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stub_left_all f cover tip wide tight low.ne (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ n₀ (by omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) y₁ own
    rw [eq,is y₀] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : x < e.y
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x lo out
  exact q.stub_left f cover tip wide tight low.ne last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) y₁) (by omega) hi ht

/-- Right end, the mirror statement. -/
theorem short_right (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.R = j.s.Q) (wide : r.L+22 ≤ j.s.Q) (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (apart : e.Apart false)
    (high : e.y < O) (over : O < e.y+(j.s.Q:ℤ)*j.s.B)
    (side : e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-77)*j.s.B ∨ O+(center j.s+22)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : ((r.L:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at room hi
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have clear : ¬e.scar (if false then 0 else j.s.Q-1) :=
    fun h => by have := tight (j.s.Q-1) (by omega) (by simpa using h); omega
  have base : Nineteen.place j.s e.y (if false then 0 else j.s.Q-1) = E := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,hE]
    ring
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, E ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < E+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-E) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-E) pos
    have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
    have neg : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨(-((O-E)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have on : n < j.s.Q := by
    have : (n:ℤ) < j.s.Q := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    omega
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) :
      ¬belonging j.A O y u := by
    rcases side with far|deep
    · have edge : (n:ℤ)+77 ≤ center j.s := by
        have : (n:ℤ)*j.s.B < (center j.s-77+1)*j.s.B := by rw [add_mul]; omega
        have := lt_of_mul_lt_mul_right this pos.le
        omega
      refine q.slim_lee f init big (c:=false) (n:=n) high.ne on ?_ (by simpa using edge) clear apart
        (by simp only [Beyond,Bool.false_eq_true,ite_false]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    have edge : center j.s+22 ≤ (n:ℤ) := by
      rw [sub_mul,one_mul] at deep
      exact le_of_mul_le_mul_right (a:=(j.s.B:ℤ)) (by omega) pos
    have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign false)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B+(m:ℤ)*j.s.B := by
      simp only [sign,Bool.false_eq_true,ite_false]; ring
    have spot {y : ℤ} {w : Time} (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) (own : belonging j.A O y w) :
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (y < E+2*j.s.B → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B := by
      obtain ⟨g,eq⟩ := on_lattice own
      have a₀ : 0 < g-(n:ℤ) := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      have a₁ : g-(n:ℤ) < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      refine ⟨(g-(n:ℤ)).toNat,by omega,by omega,fun h => ?_,?_⟩
      · have : g-(n:ℤ) < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
        omega
      rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
      omega
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.edge_none f init big (c:=false) high.ne on (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stub_right_all f cover tip wide tight high.ne' (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ (by change _ ≤ O+(n:ℤ)*j.s.B; omega)
      (by change O+(n:ℤ)*j.s.B < _; omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) (by omega) own
    rw [eq,is (by omega)] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : e.y+(j.s.Q:ℤ)*j.s.B ≤ x
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x (by omega) (by omega)
  exact q.stub_right f cover tip wide tight high.ne' last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) (by omega)) lo (by omega) ht

/-- `EndOver` from the colonies whose centre is close to the reached end. -/
theorem over_of_short (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (deep : 22 ≤ r.length) (snug : e.Snug r) (left : e.Apart true) (right : e.Apart false)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (rest : e.SlimCore r s T) : e.EndOver r s T := by
  intro t ht x mem
  obtain ⟨one,two⟩ := rest t ht x mem
  have day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans ht.1,ht.2⟩
  have inside := r.inside
  unfold Rims.length at deep
  constructor
  · intro tip low over _ place
    by_cases far : Fifteen.baseAt j.A ⟨x,t⟩+(center j.s+78)*j.s.B ≤ e.y
    · exact q.short_left f init big cover tip (by omega) (snug.1 tip) left low over (.inl far) last seen
        place.1 place.2 day ⟨rfl,mem⟩
    by_cases near : e.y ≤ Fifteen.baseAt j.A ⟨x,t⟩+(center j.s-22)*j.s.B
    · exact q.short_left f init big cover tip (by omega) (snug.1 tip) left low over (.inr near) last seen
        place.1 place.2 day ⟨rfl,mem⟩
    exact one tip (not_le.mp far) (not_le.mp near) place
  intro tip high over _ place
  by_cases far : e.y+(j.s.Q:ℤ)*j.s.B ≤ Fifteen.baseAt j.A ⟨x,t⟩+(center j.s-77)*j.s.B
  · exact q.short_right f init big cover tip (by omega) (snug.2 tip) right high over (.inl far) last seen
      place.1 place.2 day ⟨rfl,mem⟩
  by_cases near : Fifteen.baseAt j.A ⟨x,t⟩+(center j.s+22)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B
  · exact q.short_right f init big cover tip (by omega) (snug.2 tip) right high over (.inr near) last seen
      place.1 place.2 day ⟨rfl,mem⟩
  exact two tip (not_le.mp far) (not_le.mp near) place
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow


namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w T : Time} {i k n m : ℕ} {x y O : ℤ}


/-- Only a pre-hit exclusion. The pitch at m=0 is supplied by the occupied home end. -/
def CenterBandPast (e : j.RecoveryWindow) (b : Time) : Prop :=
  ∀ {c : Bool} {O : ℤ} {n m : ℕ} {z : Time}, e.y ≠ O → n < j.s.Q →
    |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) →
    (if c then center j.s ≤ (n:ℤ)+21 ∧ (n:ℤ) ≤ center j.s+86
      else (n:ℤ) ≤ center j.s+21 ∧ center j.s ≤ (n:ℤ)+86) →
    1 ≤ m → m ≤ 108 → b ≤ z+10*j.s.high → z+3*j.s.high ≤ b →
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) z

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A site near one of our ends passes its tests whenever no hit disturbs it. -/
theorem wide_test (f : funded j.s) (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) {c : Bool}
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 110*(j.s.B:ℤ))
    (away : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B y true)
    (lo : w < u+j.s.high) (hi : u ≤ v+60000000*j.s.high) :
    Fifteen.tested j.A ⟨y,u⟩ ∧ Fourteen.guard j.A.M j.A.h y u true := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  have on : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have g : Fourteen.guard j.A.M j.A.h y u true := by
    apply Fourteen.cover
    rintro t l h ⟨z,loc,bad⟩
    change z ∈ Ten.I j.s.B y true at loc
    change u < t+4*j.s.high at l
    change t ≤ u+3*j.s.high at h
    refine away z t (near_seen f size eq.symm q.land.starts (test_interior on ?_) ?_ ?_ bad) loc
    · rw [Ten.in_I] at loc
      simp only [ite_true] at loc
      rw [abs_le] at close
      have : |z-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 115*(j.s.B:ℤ) := by rw [abs_le]; omega
      omega
    · calc w < u+j.s.high := lo
        _ < t+4*j.s.high+j.s.high := add_lt_add_left l _
        _ = _ := by ring
    exact h.trans (add_le_add_left (hi.trans q.room.le) _)
  have long : j.A.M.P.upper < u := by
    change j.s.high < u
    rw [two_mul] at warm
    exact lt_of_add_lt_add_right (warm.trans_lt lo)
  exact ⟨⟨fun _ small => (long.not_ge small).elim,fun _ => g⟩,g⟩
theorem wide_loose (f : funded j.s) (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) {c : Bool}
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 105*(j.s.B:ℤ)) {A : Time} (lo : b ≤ A+10*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) :
    Loose j.A y A t ∧ ∀ z ∈ Set.Icc A t, viewed j.A y z := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wA : w ≤ A := by
    refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ lo)
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have see (x : ℤ) (out : e.Beyond c 0 x)
      (close : |x-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 110*(j.s.B:ℤ)) (z : Time) (l : w < z+j.s.high)
      (h : z ≤ t) := q.wide_test f eq warm (c:=c) close (apart.away out) l (h.trans hi)
  have step (d : Bool) : Gap15.near j.A y d = if d then y+j.s.B else y-j.s.B := rfl
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,?_⟩
  · rw [two_mul] at warm
    exact (le_self_add.trans warm).trans wA
  · exact fun z h _ => see y out (close.trans (by omega)) z ((wA.trans_lt h.1).trans_le le_self_add) h.2
  · intro d u hu live
    have by₁ : |Gap15.near j.A y d-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 110*(j.s.B:ℤ) := by
      rw [abs_le] at close ⊢
      rw [step]
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    by_cases still : e.Beyond c 0 (Gap15.near j.A y d)
    · exact fun z zu uz => see _ still by₁ z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
    have low := lo.trans (add_le_add_left hu.1 _)
    refine q.mouth_seen f eq warm clear ?_ ?_ low (hu.2.trans hi) live <;>
    · rw [step] at still ⊢
      unfold Beyond at still out
      unfold Nineteen.place
      cases c <;> cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero,Nat.cast_zero] at still out ⊢ <;>
        (try rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul]) <;> omega
  exact fun z hz x zx xz => see y out (close.trans (by omega)) x ((wA.trans hz.1).trans_lt xz) (zx.trans hz.2)
theorem wide_step (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} {g : ℤ}
    (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (site : y = O+g*j.s.B) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 105*(j.s.B:ℤ))
    (none' : ∀ z, b ≤ z+10*j.s.high → z+3*j.s.high ≤ b → ¬belonging j.A O y z)
    (mem : belonging j.A O y t) (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high) :
    ∃ dir u, b ≤ u+10*j.s.high ∧ u+j.s.low/4 ≤ t ∧ belonging j.A O (Gap15.near j.A y dir) u ∧
      (if dir then g+sign dir ≤ center j.s+21 else center j.s ≤ g+sign dir+21) := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  obtain ⟨w,u₀,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  obtain ⟨A,hA⟩ : ∃ A, A = w+299999999990*j.s.high := ⟨_,rfl⟩
  have Ab : A+10*j.s.high = b := by rw [hA,eq]; ring
  have wA : w ≤ A := by rw [hA]; exact le_self_add
  have At : A ≤ t := le_of_add_le_add_right (Ab.le.trans lo)
  obtain ⟨g₀,hg⟩ : ∃ g₀, g₀ = w+299999999997*j.s.high := ⟨_,rfl⟩
  have gA : g₀ = A+7*j.s.high := by rw [hg,hA]; ring
  have gb : g₀+3*j.s.high = b := by rw [gA,←Ab]; ring
  have Ag : A+j.s.high < g₀ := by
    rw [gA]
    exact add_lt_add_right (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right (by norm_num) pos)) _
  rcases le_or_gt t g₀ with early|gt
  · exact (none' t lo ((add_le_add_left early _).trans gb.le) mem).elim
  obtain ⟨col,see⟩ := q.wide_loose f eq warm clear apart out close (A:=A) Ab.ge hi
  have reach := q.near_lee_dates eq hi
  have short : t ≤ A+reachSpan j.s := reach.trans (add_le_add_left wA _)
  have work := j.protocol f
  by_cases whole : Column.unbroken j.A y A t
  · exfalso
    have h := col.initial work.table whole mem Ag gt.le
    have before : A+j.A.M.P.upper < g₀ := Ag
    have seen := see g₀ ⟨le_self_add.trans Ag.le,gt.le⟩
    have seen' := see t ⟨At,le_rfl⟩
    by_cases now : (atCell j.A ⟨y,g₀⟩).kind = .member
    · exact none' g₀ (by rw [gA,←Ab,add_assoc]; exact add_le_add_right le_add_self _) gb.le
        (h.loose_current col work.table before le_rfl seen' seen now).1
    obtain ⟨hold⟩ := col.lifetime (z':=⟨y,t⟩) gt.le h.2.2 before le_rfl seen short
    have old := hold.old work.table now mem.2
    have beside : |y-Nineteen.place j.s O n| ≤ 106*(j.s.B:ℤ) := by
      rw [abs_le] at close ⊢
      rw [abs_lt] at near
      omega
    have calm := q.near_lee_past f near eq
    rw [←hg] at calm
    have cap : g₀ ≤ w+reachSpan j.s := gt.le.trans reach
    refine j.quiet_old f (calm y (by omega)) warm cap cap calm on (beside.trans (by omega)) past ?_ prior
      (h.loose_colony col work.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,gt.le⟩,now,old.trans (Nat.add_le_add_left hold.charges _)⟩
    rw [min_self]
    refine wait.trans ?_
    rw [hg]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have child := birth.kept v' ⟨le_rfl,birth.latest⟩
  have copy := birth.grant.copy work.table col.width
  have parent : belonging j.A O (Gap15.near j.A y k) u := ⟨copy.2.1.trans child.1,copy.2.2.1.trans child.2⟩
  have z := (birth.grant.issued child.2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have q' : (j.A.F (j.A.h (Gap15.near j.A y k) u)).addr.val = g+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A y k,u⟩) site parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift y k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  refine ⟨k,u,Ab.ge.trans (add_le_add_left birth.first.le _),birth.read.trans birth.latest,parent,?_⟩
  unfold directionOK towards at z
  rw [q'] at z
  cases k <;> simp [sign,delta,abs_le] at z ⊢ <;> omega
theorem wide_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (base₀ : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) ≤ Nineteen.place j.s O n)
    (base₁ : Nineteen.place j.s O n < Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)+j.s.B)
    (edge : if c then (n:ℤ) ≤ center j.s+78 else center j.s ≤ (n:ℤ)+78)
    (history : e.CenterBandPast b)
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (last : T ≤ v+60000000*j.s.high)
    (close : ∀ u ∈ Set.Icc (v+140*j.s.high) T,
      (∀ w ∈ Set.Icc (v+22*j.s.high) u, ¬belonging j.A O (O+((n:ℤ)-((1:ℕ):ℤ)*sign c)*j.s.B) w) →
      ¬belonging j.A O (Nineteen.place j.s O n) u)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ T) (one : 1 ≤ m) (small : m ≤ 100) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have low : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    rw [abs_lt]; omega
  suffices all : ∀ N : ℕ, ∀ t, b ≤ t+10*j.s.high → t ≤ T → t < (N:Time)*(j.s.low/4) → ∀ m : ℕ, 1 ≤ m → m ≤ 100 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t by
    obtain ⟨N,hN⟩ := Archimedean.arch (t+j.s.low/4) low
    rw [nsmul_eq_mul] at hN
    exact all N t lo hi ((lt_add_of_pos_right _ low).trans_le hN) m one small
  intro N
  induction N with
  | zero => intro t _ _ h; simp at h
  | succ N ih =>
    intro t lo hi stamp m one small mem
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    have m₀ : 0 ≤ (m:ℤ)*j.s.B := by positivity
    have m₁ : (m:ℤ)*j.s.B ≤ 100*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
    have line : O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ) = Nineteen.place j.s O n-((m:ℤ)*j.s.B+j.s.B)*sign c := by
      unfold Nineteen.place; push_cast; ring
    have place : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) =
        if c then e.y else e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := by
      unfold Nineteen.place
      cases c
      · simp only [Bool.false_eq_true,ite_false]
        rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one]; ring
      simp
    obtain ⟨k,u,ul,ut,par,way⟩ := q.wide_step f init big diff on near clear apart rfl (by
        rw [line]
        rw [place] at base₀ base₁
        unfold Beyond
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at base₀ base₁ ⊢ <;> omega) (by
        rw [line,abs_le]
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at base₀ base₁ ⊢ <;> omega) (by
        intro z l h own
        by_cases deep : if c then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)
        · refine q.past_inner f init big (c:=c) (m:=m+1) diff on near deep (by omega) own
            (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ?_
          rcases q.land.choice with same|gone
          · exact .inl (h.trans same.le)
          exact .inr ((add_le_add_left (le_self_add.trans h) _).trans gone.le)
        exact history (c:=c) (m:=m+1) diff on near (by
          cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at edge deep ⊢ <;> omega)
          (by omega) (by omega) l h own) mem lo (hi.trans last)
    have uT : u ≤ T := (le_self_add.trans ut).trans hi
    have before (w : Time) (wu : w ≤ u) : w < (N:Time)*(j.s.low/4) := by
      have h := ((add_le_add_left wu _).trans ut).trans_lt stamp
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact lt_of_add_lt_add_right h
    by_cases dir : k=c
    swap
    · have step : k = !c := by cases c <;> cases k <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,not_true_eq_false]
      subst k
      have bound : m+2 ≤ 100 := by
        cases c <;> simp [sign] at edge way <;> omega
      have move : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) (!c) =
          O+((n:ℤ)-((m+2:ℕ):ℤ)*sign c)*j.s.B := by
        unfold Gap15.near
        change Ten.shift _ (!c) j.s.B = _
        push_cast
        cases c <;> simp [Ten.shift,sign] <;> ring
      rw [move] at par
      exact ih u ul uT (before u le_rfl) (m+2) (by omega) bound par
    subst k
    have next : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) c = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
      unfold Gap15.near
      change Ten.shift _ c j.s.B = _
      push_cast
      cases c <;> simp [Ten.shift,sign] <;> ring
    rw [next] at par
    rcases Nat.eq_zero_or_pos m with zero|some'
    swap
    · exact ih u ul uT (before u le_rfl) m some' (by omega) par
    subst m
    have base : belonging j.A O (Nineteen.place j.s O n) u := by simpa [Nineteen.place] using par
    rcases le_total u b with ub|bu
    · exact q.end_apart f diff on near (ul.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ub base
    rcases le_total u (v+140*j.s.high) with soon|late
    · exact q.rim_own f oni clear diff on near bu soon base
    refine close u ⟨late,uT⟩ (fun w hw => ih w ?_ (hw.2.trans uT) (before w hw.2) 1 le_rfl (by decide)) base
    exact (q.land.drySide.le.trans le_self_add).trans (hw.1.trans le_self_add)

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m : ℕ} {x O : ℤ}
  {r : Rims j.s}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem back_left (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0) (wide : 22 ≤ r.R) (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (apart : e.Apart true)
    (low : O < e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (history : e.CenterBandPast b)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x)
    (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : 22*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have clear : ¬e.scar (if true then 0 else j.s.Q-1) :=
    fun h => by have := tight 0 (by omega) (by simpa using h); omega
  have base : Nineteen.place j.s e.y (if true then 0 else j.s.Q-1) = e.y := by simp [Nineteen.place]
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) :
      ¬belonging j.A O y u := by
    by_cases far : O+(center j.s+78)*j.s.B ≤ e.y
    · have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
      have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
      have n₀ : center j.s+78 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←nc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.slim_lee f init big (c:=true) (n:=n) low.ne' (by omega) ?_ (by simp only [ite_true]; omega) clear apart
        (by simp only [Beyond,ite_true]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, e.y ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < e.y+j.s.B := by
      have rem₀ := Int.emod_nonneg (O-e.y) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (O-e.y) pos
      have split₀ := Int.mul_ediv_add_emod (O-e.y) j.s.B
      have neg : (O-e.y)/j.s.B < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
      refine ⟨(-((O-e.y)/j.s.B)).toNat,?_⟩
      rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
      omega
    have edge : (n:ℤ) ≤ center j.s+78 := by
      have : (n:ℤ)*j.s.B < (center j.s+78+1)*j.s.B := by rw [add_mul]; omega
      have := lt_of_mul_lt_mul_right this pos.le
      omega
    have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign true)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B := by
      simp only [sign,ite_true]; ring
    have spot {y : ℤ} {w : Time} (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) (own : belonging j.A O y w) :
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (e.y-j.s.B ≤ y → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B := by
      obtain ⟨g,eq⟩ := on_lattice own
      have a₀ : 0 < (n:ℤ)-g := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      have a₁ : (n:ℤ)-g < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      refine ⟨((n:ℤ)-g).toNat,by omega,by omega,fun h => ?_,?_⟩
      · have : (n:ℤ)-g < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
        omega
      rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
      omega
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.wide_none f init big (c:=true) low.ne' (by omega) (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) history clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stub_left_all f cover tip wide tight low.ne (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ n₀ (by omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) y₁ own
    rw [eq,is y₀] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : x < e.y
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x lo out
  exact q.stub_left f cover tip wide tight low.ne last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) y₁) (by omega) hi ht
theorem back_right (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.R = j.s.Q) (wide : r.L+22 ≤ j.s.Q) (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (apart : e.Apart false)
    (high : e.y < O) (over : O < e.y+(j.s.Q:ℤ)*j.s.B)
    (history : e.CenterBandPast b)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : ((r.L:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at room hi
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have clear : ¬e.scar (if false then 0 else j.s.Q-1) :=
    fun h => by have := tight (j.s.Q-1) (by omega) (by simpa using h); omega
  have base : Nineteen.place j.s e.y (if false then 0 else j.s.Q-1) = E := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,hE]
    ring
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, E ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < E+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-E) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-E) pos
    have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
    have neg : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨(-((O-E)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have on : n < j.s.Q := by
    have : (n:ℤ) < j.s.Q := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    omega
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) :
      ¬belonging j.A O y u := by
    by_cases far : e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-77)*j.s.B
    · have edge : (n:ℤ)+77 ≤ center j.s := by
        have : (n:ℤ)*j.s.B < (center j.s-77+1)*j.s.B := by rw [add_mul]; omega
        have := lt_of_mul_lt_mul_right this pos.le
        omega
      refine q.slim_lee f init big (c:=false) (n:=n) high.ne on ?_ (by simpa using edge) clear apart
        (by simp only [Beyond,Bool.false_eq_true,ite_false]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    have edge : center j.s ≤ (n:ℤ)+78 := by
      have : (center j.s-78)*j.s.B < (n:ℤ)*j.s.B := by rw [show center j.s-78=(center j.s-77)-1 by omega,sub_mul,one_mul]; rw [hE] at n₀; omega
      have := lt_of_mul_lt_mul_right this pos.le
      omega
    have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign false)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B+(m:ℤ)*j.s.B := by
      simp only [sign,Bool.false_eq_true,ite_false]; ring
    have spot {y : ℤ} {w : Time} (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) (own : belonging j.A O y w) :
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (y < E+2*j.s.B → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B := by
      obtain ⟨g,eq⟩ := on_lattice own
      have a₀ : 0 < g-(n:ℤ) := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      have a₁ : g-(n:ℤ) < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      refine ⟨(g-(n:ℤ)).toNat,by omega,by omega,fun h => ?_,?_⟩
      · have : g-(n:ℤ) < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
        omega
      rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
      omega
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.wide_none f init big (c:=false) high.ne on (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) history clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stub_right_all f cover tip wide tight high.ne' (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ (by change _ ≤ O+(n:ℤ)*j.s.B; omega)
      (by change O+(n:ℤ)*j.s.B < _; omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) (by omega) own
    rw [eq,is (by omega)] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : e.y+(j.s.Q:ℤ)*j.s.B ≤ x
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x (by omega) (by omega)
  exact q.stub_right f cover tip wide tight high.ne' last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) (by omega)) lo (by omega) ht

theorem over_from_past (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (deep : 22 ≤ r.length) (snug : e.Snug r) (left : e.Apart true) (right : e.Apart false)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (history : e.CenterBandPast b) : e.EndOver r s T := by
  intro t ht x mem
  have day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans ht.1,ht.2⟩
  have inside := r.inside
  unfold Rims.length at deep
  constructor
  · intro tip low over _ place
    exact q.back_left f init big cover tip (by omega) (snug.1 tip) left low over history last seen
      place.1 place.2 day ⟨rfl,mem⟩
  intro tip high over _ place
  exact q.back_right f init big cover tip (by omega) (snug.2 tip) right high over history last seen
    place.1 place.2 day ⟨rfl,mem⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

/-! R140. The full pre-capture budget on the unchanged Urgent history.
  The standing and quiet calculations extend CLAUDE_1 NearForeign and ShorePast.
  The startup bound here is from the actual initial column, independent of the stamp cone. -/
namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w : Time} {i k : ℕ} {x : ℤ}

theorem band_history (size : 100000000000 ≤ j.s.Q) :
    900000000000*j.s.high ≤ attribSpan j.s := by
  refine le_trans ?_ (show destruction j.s ≤ attribSpan j.s from le_self_add)
  unfold destruction
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have arm : 100 ≤ armCost := by decide
  have : 900000000000 ≤ 6*armCost*j.s.Q := by nlinarith
  exact_mod_cast this

/-- Damage in the last 880 billion dwells before w is damage of the window itself. -/
theorem band_seen (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (eq : a+880000000000*j.s.high = w) (base : e.u ≤ w)
    (loc : x ∈ Ten.I j.s.next.B e.y false) (low : a < t+5*j.s.high) (high : t ≤ e.v+3*j.s.high)
    (bad : j.h x t ∈ j.L.L.bad) : hitAt j.s j.L j.h e.y e.a false x t := by
  refine ⟨loc,⟨e.past f t ?_,high.trans e.stop⟩,bad⟩
  calc e.u ≤ a+880000000000*j.s.high := base.trans eq.ge
    _ < t+5*j.s.high+880000000000*j.s.high := add_lt_add_left low _
    _ = t+880000000005*j.s.high := by ring
    _ ≤ t+900000000000*j.s.high := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    _ ≤ _ := add_le_add_right (band_history size) _

/-- A column near the row is quiet if its dates or its place avoid the strike. -/
theorem band_quiet (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v)
    (eq : a+880000000000*j.s.high = w) (base : e.u ≤ w) (on : i < j.s.Q)
    (loc : 100*|x-Nineteen.place j.s e.y i| ≤ 8*(j.s.next.B:ℤ)) (stop : b ≤ e.v)
    (safe : b+3*j.s.high ≤ e.u ∨ b+20*j.s.high ≤ v ∨
      ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → 6*(j.s.B:ℤ) < |z-x|) :
    Quiet j.s j.L j.h x a b := by
  intro y side r low high bad
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide : (600:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 600 ≤ j.s.Q by omega)
  have inside : y ∈ Ten.I j.s.next.B e.y false := by
    apply test_interior on
    have := abs_sub_le y x (Nineteen.place j.s e.y i)
    omega
  have seen := band_seen f size eq base inside low (high.trans (add_le_add_left stop _)) bad
  have near := (e.close_by hit ⟨y,seen⟩).1
  rcases safe with early|after|far
  · have old : r ≤ e.u := high.trans early
    apply first.quiet y inside r (old.trans le_self_add) _ bad
    refine (hit.1.trans near).trans_le ?_
    rw [Fifteen.splitT,tau,←mul_assoc]
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    rw [p,show p₂ = 2838 by rfl]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · have bad := (after.trans_lt near).trans_le (add_le_add_left high _)
    rw [add_assoc,←add_mul] at bad
    exact bad.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact (far y r seen).not_ge side

theorem Urgent.band_row (q : e.Urgent k v a b) (f : funded j.s) (big : 400000000 ≤ p.plan.R) (lo : b ≤ t+880000000000*j.s.high) (hi : t ≤ b) :
    rowOn j.r j.h e.y t := by
  have size := j.settled_width big
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  rcases le_total t e.u with early|late
  · refine q.first.row t early ((q.land.starts.trans lo).trans (add_le_add_right ?_ _))
    unfold settleSpan settleDwells
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (show 880000000000 ≤ min 900000000000 j.s.Q by omega)
  rcases q.land.choice with same|gone
  · obtain rfl : t = e.u := le_antisymm (hi.trans same.le) late
    exact q.first.row _ le_rfl le_self_add
  have stop : t ≤ v+60000000*j.s.high := hi.trans (q.land.drySide.le.trans le_self_add)
  refine (e.dry_end f q.core q.first ⟨late,stop.trans q.room.le⟩
    (fun w h => (q.safeAge w ⟨h.1,h.2.le.trans stop⟩).below) ?_).1
  rintro ⟨w,bad,near⟩
  have h := (e.close_by q.hit bad.2).1
  have bound : v ≤ b+18*j.s.high := by
    refine h.le.trans ((add_le_add_left (near.trans (add_le_add_left hi _)) _).trans (le_of_eq (by ring)))
  rw [←gone] at bound
  exact (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) b) bound).false

theorem Urgent.band_past (q : e.Urgent k v a b) (f : funded j.s) {c : Bool} {O : ℤ} {n : ℕ} {w : Time}
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (eq : b = w+880000000000*j.s.high) :
    ∀ z, 25*|z-Nineteen.place j.s O n| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z w (w+879999999997*j.s.high) := by
  intro y dist
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have zb : w+879999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have lt : w+879999999997*j.s.high ≤ b := le_self_add.trans zb.le
  refine band_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
  · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))
    rw [abs_sub_comm (Nineteen.place j.s O n)] at this
    omega
  rcases q.land.choice with same|gone
  · exact .inl (zb.le.trans same.le)
  exact .inr (.inl ((add_le_add_left lt _).trans gone.le))

/-- A clear time band behind either exterior end. The guard stretches
  past the basis of the last-age exclusion on both sides. -/
structure BandSupply (j : Stage p d) (O : ℤ) (n : ℕ) (w b : Time) : Prop where
  when' : b = w+880000000000*j.s.high
  warm : 2*j.s.high ≤ w
  blank : ∀ u, w ≤ u → u ≤ b → ¬atIndex j.r j.h O n u
  tests : ∀ x, |x-Nineteen.place j.s O n| ≤ 312*(j.s.B:ℤ) → ∀ u, w ≤ u → u+3*j.s.high ≤ b →
    Fifteen.tested j.A ⟨x,u⟩ ∧ Fourteen.guard j.M j.h x u true
  cold : ∀ x, |x-Nineteen.place j.s O n| ≤ 312*(j.s.B:ℤ) → ∀ u, w+200000*j.s.high ≤ u → u+3*j.s.high ≤ b →
    Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = O →
    ¬Mature (atCell j.A ⟨x,u⟩) (15000000*j.s.Q)

theorem Urgent.band_supply (q : e.Urgent k v a b) (f : funded j.s) (big : 400000000 ≤ p.plan.R)
    {c : Bool} {O : ℤ} {n : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ)) :
    ∃ w, BandSupply j O n w b := by
  have size := j.settled_width big
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have started : 900000000000*j.s.high < b := by
    by_contra! short
    have len : e.u ≤ 0+settleSpan j.s := by
      rw [zero_add]
      refine q.land.starts.trans (short.trans ?_)
      unfold settleSpan settleDwells
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 900000000000 ≤ min 900000000000 j.s.Q by omega)) zero_le
    obtain ⟨here,live⟩ := (q.first.row 0 zero_le len).2.2 0 (show 0 < j.s.Q by omega)
    have h : (j.data (Nineteen.place j.s e.y 0) 0).kind = .member := live
    exact Kind.noConfusion ((dormant_zero (j:=j) (x:=Nineteen.place j.s e.y 0) here.1).1.symm.trans h)
  obtain ⟨w,eq⟩ := exists_add_of_le ((mul_le_mul_of_nonneg_right
    (by norm_num : (880000000000:Time) ≤ 900000000000) zero_le).trans started.le)
  rw [add_comm] at eq
  have warm : 2*j.s.high ≤ w := by
    refine le_of_add_le_add_right (a:=880000000000*j.s.high) ?_
    rw [←eq,←add_mul]
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans started.le
  have prior (u : Time) (lo : w ≤ u) (hi : u ≤ b) : ¬atIndex j.r j.h O n u := by
    have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
    have row := q.band_row f big (eq.le.trans (add_le_add_left lo _)) hi
    exact clash j.ok.1.1 diff near ⟨(row.2.2 _ oni).1.1,row.1.2 _ oni⟩
  have pre := q.band_past f near eq
  have vb : w+879999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have pre' (x : ℤ) (close : |x-Nineteen.place j.s O n| ≤ 312*(j.s.B:ℤ)) :
      Quiet j.s j.L j.h x w (w+879999999997*j.s.high) := by
    have wide : (7800:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1]
      exact_mod_cast Nat.mul_le_mul_right j.s.B (show 7800 ≤ j.s.Q by omega)
    exact pre x (by omega)
  refine ⟨w,eq,warm,prior,?_,?_⟩
  · intro x close u wu ub
    exact j.quiet_test (pre' x close) warm (by simp) (wu.trans_lt (lt_add_of_pos_right _ pos))
      (le_of_add_le_add_right (ub.trans vb.ge))
  intro x close u wu ub own mature
  have cut := le_of_add_le_add_right (ub.trans vb.ge)
  have cap : w+879999999997*j.s.high ≤ w+reachSpan j.s := by
    unfold Locus.reachSpan
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 879999999997 ≤ 10000000*j.s.Q by omega)
  have old : w+j.s.high < w+2*j.s.high := by rw [two_mul]; exact add_lt_add_right (lt_add_of_pos_right _ pos) _
  refine j.quiet_old f ((pre' x close).inside le_rfl cut) warm (cut.trans cap) cap pre on close old ?_
    (prior _ le_self_add ?_) own mature
  · rw [min_eq_left cut,add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans wu
  · rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {a b t u v w A T : Time} {n m : ℕ} {y O : ℤ}

theorem BandSupply.since_empty (wall : BandSupply j O n w b) (size : 900000000000 ≤ j.s.Q) (f : funded j.s) {g : ℤ}
    (close : |y-Nineteen.place j.s O n| ≤ 108*(j.s.B:ℤ)) (site : y = O+g*j.s.B)
    (ready : w+200000*j.s.high ≤ A)
    (gap : ∀ z, A ≤ z → z ≤ A+3*j.s.high → ¬belonging j.A O y z)
    (mem : belonging j.A O y t) (lo : A ≤ t) (hi : t+3*j.s.high ≤ b) :
    ∃ dir u, A ≤ u ∧ u+j.s.low/4 ≤ t ∧ belonging j.A O (Gap15.near j.A y dir) u ∧
      (if dir then g+sign dir ≤ center j.s+21 else center j.s ≤ g+sign dir+21) := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wA : w < A := (lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_le ready
  have test (x : ℤ) (dist : |x-y| ≤ (j.s.B:ℤ)) (z : Time) (l : A ≤ z) (h : z ≤ t) :
      viewed j.A x z := by
    intro r rz zr
    have wr : w ≤ r := by
      have tmp : w+j.s.high ≤ z := by
        refine le_trans ?_ (ready.trans l)
        simpa using (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 200000) pos.le) w)
      exact (lt_of_add_lt_add_right (tmp.trans_lt zr)).le
    exact wall.tests x (by have := abs_sub_le x y (Nineteen.place j.s O n); omega) r wr
      ((add_le_add_left (rz.trans h) _).trans hi)
  have col : Column j.A y A t := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · have warm := wall.warm
      rw [two_mul] at warm
      exact (le_self_add.trans warm).trans wA.le
    · exact fun r h _ => wall.tests y (by omega) _ (wA.le.trans h.1.le)
        ((add_le_add_left h.2 _).trans hi)
    intro d z hz
    exact test _ (by
      change |Ten.shift y d j.s.B-y| ≤ _
      cases d <;> simp [Ten.shift]) z hz.1 hz.2
  have short : t ≤ A+reachSpan j.s := by
    refine (le_self_add.trans hi).trans (wall.when'.le.trans (add_le_add wA.le ?_))
    unfold Locus.reachSpan
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (show 880000000000 ≤ 10000000*j.s.Q by omega)
  let g₀ := A+3*j.s.high
  have gt : g₀ < t := lt_of_not_ge (fun h => gap _ lo h mem)
  have work := j.protocol f
  by_cases whole : Column.unbroken j.A y A t
  · exfalso
    have before : A+j.A.M.P.upper < g₀ := by
      change A+j.s.high < A+3*j.s.high
      simpa using (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (1:Time)<3) pos) A)
    have h := initial_segment col work.table whole mem before gt.le
    have seen := test y (by simp) g₀ le_self_add gt.le
    have seen' := test y (by simp) t lo le_rfl
    by_cases now : (atCell j.A ⟨y,g₀⟩).kind = .member
    · exact gap _ le_self_add le_rfl (h.current col work.table before le_rfl seen' seen now).1
    obtain ⟨hold⟩ := h.history col before le_rfl seen short
    have old := hold.old work.table now mem.2
    exact wall.cold y (by omega) g₀ (ready.trans le_self_add)
      ((add_le_add_left gt.le _).trans hi) (h.colony col work.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,gt.le⟩,now,old.trans (Nat.add_le_add_left hold.charges _)⟩

  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have child := birth.kept v' ⟨le_rfl,birth.latest⟩
  have copy := birth.grant.copy work.table col.width
  have parent : belonging j.A O (Gap15.near j.A y k) u := ⟨copy.2.1.trans child.1,copy.2.2.1.trans child.2⟩
  have z := (birth.grant.issued child.2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have q' : (j.A.F (j.A.h (Gap15.near j.A y k) u)).addr.val = g+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A y k,u⟩) site parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift y k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  refine ⟨k,u,birth.first.le,birth.read.trans birth.latest,parent,?_⟩
  unfold directionOK towards at z
  rw [q'] at z
  cases k <;> simp [sign,delta,abs_le] at z ⊢ <;> omega

theorem BandSupply.no_later (wall : BandSupply j O n w b) (size : 900000000000 ≤ j.s.Q) (f : funded j.s)
    {c : Bool} (on : n < j.s.Q)
    (edge : if c then (n:ℤ) ≤ center j.s+86 else center j.s ≤ (n:ℤ)+86)
    (ready : w+200000*j.s.high ≤ A)
    (gap : ∀ m : ℕ, 1 ≤ m → m ≤ 108 → ∀ z, A ≤ z → z ≤ A+3*j.s.high →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) z)
    (lo : A ≤ t) (hi : t+3*j.s.high ≤ b) (one : 1 ≤ m) (small : m ≤ 108) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have low : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  suffices all : ∀ N : ℕ, ∀ t, A ≤ t → t+3*j.s.high ≤ b → t < (N:Time)*(j.s.low/4) → ∀ m : ℕ, 1 ≤ m → m ≤ 108 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t by
    obtain ⟨N,hN⟩ := Archimedean.arch (t+j.s.low/4) low
    rw [nsmul_eq_mul] at hN
    exact all N t lo hi ((lt_add_of_pos_right _ low).trans_le hN) m one small
  intro N
  induction N with
  | zero => intro t _ _ h; simp at h
  | succ N ih =>
    intro t lo hi stamp m one small mem
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    have m₀ : 0 ≤ (m:ℤ)*j.s.B := by positivity
    have m₁ : ((m:ℤ)+1)*j.s.B ≤ 108*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
    rw [add_mul,one_mul] at m₁
    have line : O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ) = Nineteen.place j.s O n-((m:ℤ)*j.s.B+j.s.B)*sign c := by
      unfold Nineteen.place; push_cast; ring
    obtain ⟨k,u,ul,ut,par,way⟩ := wall.since_empty size f (y:=O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ)) (by
      rw [line,abs_le]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> omega)
      rfl ready (gap _ (by omega) small) mem lo hi
    have uT : u+3*j.s.high ≤ b := (add_le_add_left (le_self_add.trans ut) _).trans hi

    have before (w : Time) (wu : w ≤ u) : w < (N:Time)*(j.s.low/4) := by
      have h := ((add_le_add_left wu _).trans ut).trans_lt stamp
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact lt_of_add_lt_add_right h
    by_cases dir : k=c
    swap
    · have step : k = !c := by cases c <;> cases k <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,not_true_eq_false]
      subst k
      have bound : m+2 ≤ 108 := by
        cases c <;> simp [sign] at edge way <;> omega
      have move : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) (!c) =
          O+((n:ℤ)-((m+2:ℕ):ℤ)*sign c)*j.s.B := by
        unfold Gap15.near
        change Ten.shift _ (!c) j.s.B = _
        push_cast
        cases c <;> simp [Ten.shift,sign] <;> ring
      rw [move] at par
      exact ih u ul uT (before u le_rfl) (m+2) (by omega) bound par
    subst k
    have next : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) c = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
      unfold Gap15.near
      change Ten.shift _ c j.s.B = _
      push_cast
      cases c <;> simp [Ten.shift,sign] <;> ring
    rw [next] at par
    rcases Nat.eq_zero_or_pos m with zero|some'
    swap
    · exact ih u ul uT (before u le_rfl) m some' (by omega) par
    subst m
    have base : belonging j.A O (Nineteen.place j.s O n) u := by simpa [Nineteen.place] using par
    exact wall.blank u (le_self_add.trans (ready.trans ul)) (le_self_add.trans uT)
      (present_member (c:=j.c) (M:=j.M) rfl base j.ground on)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}
  {x : ℤ} {a b c t u w : Time}

def retiresHere (j : Stage p d) (x : ℤ) (u : Time) :=
  member j.A x u ∧ Control.ending (j.readControl x u) ∧
    (j.A.F (j.A.h x u)).doomed = true

theorem gone_on_cut (hit : retiresHere j x u) (call : producedAt j.A x u w) :
    ¬member j.A x w := by
  intro m
  have f : Control.Follows (j.inputAt x u) (j.data x w) := j.physical (atTime j.h u) x _ call
  have old : (j.inputAt x u).center.2.kind = .member := hit.1
  have now : (j.data x w).kind = .member := m
  rcases (f.survivor (by rw [old];trivial) (by rw [now];trivial)).2 with h|h
  · exact h.1 hit.2.1
  · exact h.2.1 (.inl hit.2.2)

def lateOrder (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  member j.A x t ∧ (j.A.F (j.h x t)).doomed = true ∧
    j.s.U-2*j.s.Q < (j.A.F (j.h x t)).age.val

private theorem starts_late (f : funded j.s) (call : producedAt j.A x u w)
    (held : holdsUntil j.A x u w) (old : ¬lateOrder j x u) (new : lateOrder j x w) :
    (j.A.F (j.h x w)).age.val ≤ j.s.U-2*j.s.Q+1 := by
  have now : (j.data x w).kind = .member := new.1
  have after : (j.data x w).kind.live := by rw [now];trivial
  have follow := j.physical (atTime j.h u) x _ call
  by_cases live : (j.inputAt x u).center.2.kind.live
  · have before : (j.inputAt x u).center.2.kind = .member := by
      obtain ⟨_,step⟩ := follow.survivor live after
      have h := follow.head after.1
      rcases step with ⟨_,e⟩ | ⟨_,_,e⟩
      · rw [e] at h
        exact (congrArg Head.kind h).symm.trans now
      rw [e] at h
      have : (j.data x w).core.val.age.val = 0 := congrArg (fun h => h.age.val) h
      have hi : j.s.U-2*j.s.Q < (j.data x w).core.val.age.val := new.2.2
      omega
    have prev := doom_back (j:=j) follow before now new.2.1 new.2.2
    change (j.A.F (j.h x u)).doomed = true ∧ j.s.U-2*j.s.Q ≤ (j.A.F (j.h x u)).age.val at prev
    have eq : (j.A.F (j.h x u)).age.val = j.s.U-2*j.s.Q :=
      le_antisymm (not_lt.mp fun h => old ⟨before,prev.1,h⟩) prev.2
    have near := near_age (j.unit_on follow before now)
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    have q := (stages j.s).1
    change (j.A.F (j.h x w)).age.val = (j.A.F (j.h x u)).age.val ∨
      (j.A.F (j.h x w)).age.val = (j.A.F (j.h x u)).age.val+1 ∨
      (j.A.F (j.h x u)).age.val = (j.A.F (j.h x w)).age.val+1 ∨
      ((j.A.F (j.h x u)).age.val+1 = j.s.U ∧ (j.A.F (j.h x w)).age.val = 0) ∨
      ((j.A.F (j.h x u)).age.val = 0 ∧ (j.A.F (j.h x w)).age.val+1 = j.s.U) at near
    omega
  rcases (j.table f).inward call held live after (.inr now) with ⟨miss,_⟩ | ⟨dir,born⟩
  · exact absurd miss (now.trans_ne (by decide))
  exact (RecoveryWindow.born_unforged f born new.1 new.2).elim

/-- A late order after a nonmember has too little time to reach the final age. -/
theorem short_order (f : funded j.s) (width : 900000000000 ≤ j.s.Q)
    (checks : ∀ v, a < v → v ≤ t → Fifteen.tested j.A ⟨x,v⟩ ∧ Fourteen.guard j.M j.h x v true)
    (l : a ≤ t) (len : t ≤ a+800000000000*j.s.high) (atA : ¬member j.A x a) :
    ¬retiresHere j x t := by
  intro hit
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have last : (j.A.F (j.h x t)).age.val = j.s.U-1 := hit.2.1.1
  let P := fun y => (j.A.F y).kind = .member ∧ (j.A.F y).doomed = true ∧ j.s.U-2*j.s.Q < (j.A.F y).age.val
  have liveT : P (j.h x t) := ⟨hit.1,hit.2.2,by omega⟩
  have reg := j.ground.regular
  obtain ⟨r,ra,sw,eqr,top⟩ := latest reg.right reg.finite x a
  have off : ¬P (j.h x r) := fun h => atA (by unfold member; rw [eqr]; exact h.1)
  obtain ⟨i,b,ri,si,ib,bt,miss,on⟩ := enters reg.right reg.finite P sw (ra.trans l) off liveT
  have ab : a < b := by
    by_contra! ba
    exact (ri.trans_lt ib.1).not_ge (top b ba ib.2.1)
  have check := checks b ab bt
  have live := on b ⟨le_rfl,bt⟩
  have old : j.M.L.present (j.h x i) := by
    have here : (atCell j.A ⟨x,b⟩).kind.live := by
      change (j.A.F (j.A.h x b)).kind.live
      rw [live.1]; trivial
    rcases prior_live j.A j.ground check.1 here with ⟨z,_⟩|⟨_,e,pres⟩
    · exact ((zero_le.trans_lt ab).ne' z).elim
    have left : leftValue j.h x b (j.h x i) :=
      ⟨i,ib.1,fun _ l k => throughout reg.right ib l.le k⟩
    rwa [left_unique left e]
  obtain ⟨u,iu,lag,_,eq,act⟩ := Fourteen.observation j.ground.tests reg.right reg.finite si ib old check.2
  have held : holdsUntil j.A x u b := fun _ l =>
    (throughout reg.right ib (iu.le.trans l.1) l.2).trans eq.symm
  have first := starts_late f (u:=u) (w:=b) (x:=x) act held
    (show ¬P (j.A.h x u) from by rwa [eq]) live
  have cap : j.fundedAt x b t (fun n z => z.kind = .member ∧ j.s.U-2*j.s.Q < z.repair.age.val ∧
        z.repair.age.val ≤ j.s.U-2*j.s.Q+1+n) := by
    refine pay_calls _ bt (fun v h k => (checks v (ab.trans h) k).2)
      ⟨live.1,live.2.2,first⟩ (fun _ _ h => h.1.trans_ne (by decide)) ?_
    rintro y by' yt _ c _ _ _ follow n _ ⟨m,hi,cap⟩
    have now := on y ⟨by'.le,yt⟩
    have mem : (j.data x y).kind = .member := now.1
    refine ⟨mem,now.2.2,?_⟩
    have near := near_age (j.unit_on follow m mem)
    change (j.data x y).repair.age.val = (j.data x c).repair.age.val ∨
      (j.data x y).repair.age.val = (j.data x c).repair.age.val+1 ∨
      (j.data x c).repair.age.val = (j.data x y).repair.age.val+1 ∨
      ((j.data x c).repair.age.val+1 = j.s.U ∧ (j.data x y).repair.age.val = 0) ∨
      ((j.data x c).repair.age.val = 0 ∧ (j.data x y).repair.age.val+1 = j.s.U) at near
    omega
  obtain ⟨n,paid,⟨_,_,bound⟩,_⟩ := cap
  have ratio : j.s.high ≤ 2*j.s.low := by
    have h := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at h ⊢
    linarith [(j.s.low).coe_nonneg]
  change b+(n:Time)*j.s.low ≤ t+j.s.low at paid
  have few : n ≤ 1600000000001 := by
    have cost : (n:Time)*j.s.low ≤ (1600000000001:Time)*j.s.low := by
      simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
        at paid len ratio ab ⊢
      linarith
    have h := le_of_mul_le_mul_right cost (show 0 < j.s.low from j.M.P.pos)
    exact_mod_cast h
  change (j.A.F (j.h x t)).age.val ≤ j.s.U-2*j.s.Q+1+n at bound
  omega

/-- The exact two guards needed by the two Window.early calls. -/
theorem one_clear_slot (f : funded j.s) (width : 900000000000 ≤ j.s.Q)
    (checks : ∀ v, a < v → v ≤ t → Fifteen.tested j.A ⟨x,v⟩ ∧ Fourteen.guard j.M j.h x v true)
    (len : t ≤ a+800000000000*j.s.high) (apart : b+j.s.high < c) :
    (∀ u w : Time, a ≤ w → w ≤ b → u < w → w ≤ u+j.s.high → producedAt j.A x u w → ¬retiresHere j x u) ∨
    (∀ u w : Time, c ≤ w → w ≤ t → u < w → w ≤ u+j.s.high → producedAt j.A x u w → ¬retiresHere j x u) := by
  by_cases h : ∃ u w, a ≤ w ∧ w ≤ b ∧ producedAt j.A x u w ∧ retiresHere j x u
  · obtain ⟨u,w,aw,wb,call,hit⟩ := h
    right
    intro l y cy yt ly yl _
    have wl : w ≤ l := le_of_add_le_add_right
      ((add_le_add_left wb _).trans (apart.le.trans (cy.trans yl)))
    exact short_order f width (fun v wv vl => checks v (aw.trans_lt wv) (vl.trans (ly.le.trans yt)))
      wl ((ly.le.trans yt).trans (len.trans (add_le_add_left aw _))) (gone_on_cut hit call)
  left
  exact fun u w aw wb _ _ call hit => h ⟨u,w,aw,wb,call,hit⟩
end
end Gacs.Paper.Frontier.Stage
