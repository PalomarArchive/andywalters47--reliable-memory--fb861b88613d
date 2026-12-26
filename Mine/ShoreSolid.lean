module

public import Mine.ShorePast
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

/-! What a member beside a long empty pitch leaves behind, wherever the centre of its colony lies.

In prose. Let the pitch y be empty of members of O during ten billion dwells, and suppose that in that time no pitch of
the strip of 120 behind y is born from its front, that is from the neighbour nearer to y. Then the family argument of §17
(oldest root first; loads rise toward y; every member of the frontmost family is exposed or beside a higher load, is
marked, gives no more births and dies from the front) works without its sector premise, which asked for a centre 200 or
more pitches behind y. Its tariff is below ten billion dwells, so no member of O is left within 32 pitches of y.
A birth from the front needs a donor in front of an empty pitch. So it never happens in a run without holes
(`past_solid`), and by the direction rule never more than 21 pitches in front of the centre (`past_outer_near`).
What stays open is a run with a hole near the centre that is refilled from our side (`past_refill`). -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

/-- `RimTests` with the sector replaced by: no pitch of the strip is born from its front, and none of the members behind y
is an end cell on the side of y. -/
structure RearTests (A : Scene s S D) (o y : ℤ) (j : Bool) (a b : Time) : Prop where
  behind : ∀ i ≤ 120, ∀ t u v, t ≤ b → ¬Taken A ((ray s y j).place i) (startRim s a) t o u v (!j)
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

namespace RearTests

section
variable (w : RearTests A o y j a b)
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
theorem fromInside {k : Bool} (w : RearTests A o y j a b) (cnt : i ≤ 120)
    (_ : Protocol p) (done : t ≤ b)
    (birth : Taken A ((ray s y j).place i) (startRim s a) t o u v k) : k = j := by
  by_contra no
  have back : k = !j := by cases k <;> cases j <;> first | rfl | exact (no rfl).elim
  subst k
  exact w.behind i cnt t u v done birth

section
variable (w : RearTests A o y j a b) (d : Protocol p) (clk : ClearClock p Boundary.clearDelay)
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
    (cap : i+n ≤ 120) (first : startRim s a < t) (done : t ≤ b)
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
    obtain rfl := w.fromInside cnt d done birth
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

/-- The 75 inner pitches needed at the largest terminal
offset fit, including each supporting line's own receipts. -/
theorem classify (orders : germOrders A)
    (cap : i ≤ 75) (first : startRim s a < t) (done : t ≤ b)
    (mem : belonging A o ((ray s y j).place i) t) :
    ∃ k, Heir p (ray s y j) o (startRim s a) i t k :=
  w.origin d clk orders (n:=healSpan) (by rw [show healSpan=43 by decide]; omega)
    first done (load_bound p _) mem
end

section
variable (w : RearTests A o y j a b) (d : Protocol p)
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
theorem outer (w : RearTests A o y j a b) (law : Table A)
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
variable (w : RearTests A o y j a b) (d : Protocol p)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
include w d clk orders

/-- The physical branch on an interior member of the first
surviving class. Every sibling ahead must itself belong to
that class, and the real 14.22 input sees its greater load. -/
theorem leastClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q) :
    anyExposed (rimRead p (ray s y j) (i+1) t) ∨
    (Heir p (ray s y j) o (startRim s a) i t q ∧
      Fourteen.higher (rimRead p (ray s y j) (i+1) t)) := by
  have at₀ := here.current.2
  have h := here.distance.1.trans limit
  have start := warm.trans now.1
  have eligible := w.inner _ (by omega) (Nat.succ_pos i) _ at₀
  rcases pressure_or_bond p at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.classify d clk orders (by omega)
    ((geared s a).trans_le start) now.2 act
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise clk) here same limit now.2).resolve_left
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
variable (w : RearTests A o y j a b)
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
theorem markedClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (done : t ≤ b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime s (n+1) ≤ t) :
    (p.repair (A.h ((ray s y j).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.distance.1.trans limit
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
variable (w : RearTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- After all the permitted marking intervals, a remaining
member has been there continuously since the indicated date.
There can be no later replacement from the same root. -/
theorem settledClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (done : t ≤ b) (here : Heir p (ray s y j) o (startRim s a) i t q) :
    family p (ray s y j) o (startRim s a) i q v t := by
  have paid : beginRim s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift d clk (here.distance.1.trans limit) paid done here).resolve_right ?_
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
theorem recedes (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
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
    apply (w.service law clk (pos.trans limit) ((warm.trans uv).trans sub) done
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
theorem extinct (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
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
variable (w : RearTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- Once the marking allowance has passed, a single new
absence forces extinction within this root's Die allowance.
This remains valid if the target later becomes occupied. -/
theorem lastPortion (limit : q ≤ 75) :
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
theorem price (limit : q ≤ 76) :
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
      ((add_le_add fee (w.lastPortion d law clk orders (by omega : n ≤ 75))).trans ?_))
    repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (nextPrice s n)
end

end RearTests

/-- The tariff of §17 for a strip without births from the front. -/
theorem rear_cost {k : ℕ} (w : RearTests A o y j a b) (d : Protocol p) (law : p.writes)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A) (limit : k ≤ 32)
    (seen : belonging A o ((ray s y j).place k) b) :
    volume (misses A o y a b) ≤ ENNReal.ofReal ((tariff k:ℝ)*s.high) := by
  let n := k+healSpan+1
  have small : n ≤ 76 := by unfold n; rw [show healSpan=43 by decide]; omega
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
    obtain ⟨q,real⟩ := w.classify d clk orders (by omega) young le_rfl seen
    exact all q (Nat.lt_succ_of_le real.limited) k b age.2.2 le_rfl real
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add_left span _).trans ?_))
  rw [Real.volume_Ioc,beginRim,NNReal.coe_add,add_sub_cancel_left]
  push_cast
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast tariffRoom k limit) (by positivity))

/-- Without births from the front no member is left within 32 pitches of a pitch that was empty for ten billion dwells. -/
theorem rear_none {k : ℕ} (w : RearTests A o y j a b) (d : Protocol p) (law : p.writes)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A) (limit : k ≤ 32)
    (empty : ∀ t ∈ Set.Icc a b, ¬belonging A o y t)
    (room : a+10000000000*s.high ≤ b) : ¬belonging A o ((ray s y j).place k) b := by
  intro seen
  obtain ⟨t,low,high,here⟩ := member_date (i:=10000000000) (rear_cost w d law clk orders limit seen)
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
theorem Urgent.past_refill (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (wide' : if c then 120 ≤ n else n+120 < j.s.Q) (small : m ≤ 32)
    (span : g+10000000000*j.s.high = t) (lo : b ≤ t+90000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) :
    ∃ l : ℕ, l < 120 ∧ (if c then (n:ℤ)-l ≤ center j.s+21 else center j.s ≤ (n:ℤ)+l+21) ∧ ∃ z u' v',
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
  have tests : RearTests j.A O (Nineteen.place j.s O n) (!c) g t := by
    refine ⟨?_,?_,gt,?_,?_,?_,?_⟩
    · intro l hl z u' v' zt birth
      rcases Nat.eq_zero_or_pos l with rfl|one
      · have here := birth.kept v' ⟨le_rfl,birth.latest⟩
        rw [ray_zero] at here
        exact void v' ⟨((le_self_add.trans_lt birth.first).trans birth.prior).le,birth.latest.trans zt⟩ here
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' one
      rw [ray,Bool.not_not] at birth
      have work := j.protocol f
      have col := j.quiet_column (seen (l+1) hl) ready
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
  exact rear_none tests (j.protocol f) j.writes j.clearClock j.orders small void span.le (by rwa [ray])
/-- `past_outer` for every centre 141 or more pitches outside our end. -/
theorem Urgent.past_outer_near (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (far : if c then center j.s+141 ≤ (n:ℤ) else (n:ℤ)+141 ≤ center j.s) (small : m ≤ 32)
    (span : g+10000000000*j.s.high = t) (lo : b ≤ t+90000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  intro mem
  have size := q.core.size
  have half : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨l,hl,way,_⟩ := q.past_refill f init big diff on near
    (by cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) small span lo safe mem
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far way <;> omega

/-- From g to t the members of O on the 120 pitches beyond its pitch n, away from us, have no hole behind a member. -/
def solidRun (j : Stage p d) (O : ℤ) (n : ℕ) (c : Bool) (g t : Time) : Prop :=
  ∀ l : ℕ, l < 120 → ∀ z ∈ Set.Icc g t, belonging j.A O (O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B) z →
    belonging j.A O (O+((n:ℤ)-((l+1:ℕ):ℤ)*sign c)*j.s.B) z

/-- Before the strike no member of a colony stands within 32 pitches of our end if its run there had no hole for the ten
billion dwells before. The centre may lie anywhere, also right at our end. -/
theorem Urgent.past_solid (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (wide : if c then 120 ≤ n else n+120 < j.s.Q) (small : m ≤ 32)
    (span : g+10000000000*j.s.high = t) (run : solidRun j O n c g t) (lo : b ≤ t+90000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  intro mem
  obtain ⟨l,hl,_,z,u',v',zt,birth,parent⟩ := q.past_refill f init big diff on near wide small span lo safe mem
  have here := run l hl u' ⟨(le_self_add.trans_lt birth.first).le,birth.prior.le.trans (birth.latest.trans zt)⟩ parent
  have idle := birth.idle (j.protocol f) ⟨le_rfl,birth.prior⟩
  rw [here.2] at idle
  contradiction

/-- `outer_early` with 141 for 200. A member there would need members at that
pitch for most of the ten billion dwells before. -/
theorem Urgent.outer_early_near (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 32) (far : if c then center j.s+m+141 ≤ (n:ℤ) else (n:ℤ)+m+141 ≤ center j.s)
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
      RearTests j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c) g h := by
    have calm (l : ℕ) (hl : l ≤ 120) : Quiet j.s j.L j.h (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) w t :=
      q.near_lee_quiet f near (by omega) eq hi (ext _ (by omega))
    have start : w ≤ g := le_self_add.trans first
    have ready := warm.trans start
    have seen (l : ℕ) (hl : l ≤ 120) := Quiet.inside (calm l hl) start done
    refine ⟨?_,?_,step,short,?_,?_,?_⟩
    · intro l hl z u' v' zh birth
      rw [ray,Bool.not_not] at birth
      have col := j.quiet_column (seen l hl) ready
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
    (rear_cost tests work j.writes j.clearClock j.orders (Nat.zero_le 32) (by rwa [ray_zero]))
    (by decide) (by simpa using room)
  replace zh : z ≤ A+4000000000*j.s.high := by simpa using zh
  obtain ⟨g,hg⟩ := exists_add_of_le (show 10000000000*j.s.high ≤ z from
    le_trans (by rw [hA]; exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) zl.le)
  rw [add_comm] at hg
  have zb : z+3*j.s.high ≤ b := (add_le_add_left zh _).trans mid
  refine q.past_outer_near f init big diff on near (by
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) small hg.symm ?_ ?_ early
  · rw [←Ab]
    exact add_le_add zl.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  rcases q.land.choice with same|gone
  · exact .inl (zb.trans same.le)
  exact .inr ((add_le_add_left (le_self_add.trans zb) _).trans gone.le)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Seventeen.Locus.rear_none
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.past_refill
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.past_outer_near
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.past_solid
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.outer_early_near
