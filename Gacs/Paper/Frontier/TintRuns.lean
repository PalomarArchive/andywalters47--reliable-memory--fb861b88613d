module

public import Gacs.Paper.Frontier.PathHue
public import Gacs.Paper.S17.SlicePaid

/-! §§14.19-22, 16.3. The grant lines of one color. A receipt copies the color of its donor, so the whole price of
§16.3 can be charged for the members of one color as soon as no old nonmember of this color is left. Old nonmembers
of the other color may stand in the strip. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus.Tint
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15 Frontier.Cradle.Splice
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j k c : Bool}

/-- A member of the origin o with the color c. -/
def tinted (A : Scene s S D) (c : Bool) (o x : ℤ) (t : Time) :=
  belonging A o x t ∧ (atCell A ⟨x,t⟩).color = c

/-- The strip tests of §16.3. Only old nonmembers of the color c
are excluded. -/
structure Tests (A : Scene s S D) (c : Bool) (o y : ℤ) (j : Bool) (a b : Time) : Prop where
  geometry : sector s o y j
  first : a ≤ b
  span : b ≤ a+11000000000*s.high
  columns : ∀ i ≤ 120, Column A ((ray s y j).place i) a b
  see : ∀ i ≤ 120, ∀ t ∈ Set.Icc a b, viewed A ((ray s y j).place i) t
  older : ∀ i ≤ 120, ∀ t ∈ Set.Icc (a+2*s.high) b,
    let x := (ray s y j).place i
    Twelve.colony x (atCell A ⟨x,t⟩).toHead = o → (atCell A ⟨x,t⟩).color = c →
    ¬Mature (atCell A ⟨x,t⟩) (15000000*s.Q)
  stable : Fixed A

/-- A grant line whose last member has the color c. -/
def Kin (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a : Time) (i : ℕ) (t : Time) (q : ℕ) :=
  Heir p r o a i t q ∧ (atCell A ⟨r.place i,t⟩).color = c

theorem Kin.current {r : Rim} (h : Kin p c r o a i t q) :
    a < t ∧ tinted A c o (r.place i) t := ⟨h.1.current.1,h.1.current.2,h.2⟩

/-- A held cell has kept its color since the warm-up of its unbroken column. -/
theorem old_hue (stable : Fixed A) (law : Table A) (col : Column A x a b) (holds : Column.unbroken A x a b)
    (late : a+s.high < t) (upto : t ≤ b) (live : (atCell A ⟨x,b⟩).kind.live) (seen : viewed A x t)
    (cost : b ≤ a+reachSpan s) : (atCell A ⟨x,t⟩).color = (atCell A ⟨x,b⟩).color := by
  rw [←col.high] at late
  obtain ⟨h⟩ := col.lifetime (z':=⟨x,b⟩) upto
    (fun v k => col.old_live holds (late.trans_le k.1) k.2 law live) late le_rfl seen cost
  exact flows stable h

/-- All the letters of one granted life have one color. -/
theorem kept_hue (stable : Fixed A) (col : Column A x a b) (e : Taken A x a b o u v k)
    (cost : b ≤ a+reachSpan s) (r : t ∈ Set.Icc v b) :
    (atCell A ⟨x,t⟩).color = (atCell A ⟨x,b⟩).color :=
  (taken_hue stable (col.short r.2) (e.earlier r.1 r.2) (r.2.trans cost)).symm.trans
    (taken_hue stable col e cost)

def family (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a : Time) (i q : ℕ) (u t : Time) :=
  ∀ w ∈ Set.Icc u t, Kin p c r o a i w q

/-- The tests for both colors contain those for one color. -/
theorem Tests.of (w : RimTests A o y j a b) (h : Fixed A) : Tests A c o y j a b :=
  ⟨w.geometry,w.first,w.span,w.columns,w.see,fun i l t r base _ => w.older i l t r base,h⟩

namespace Tests
variable (w : Tests A c o y j a b)
include w

theorem short : b ≤ a+reachSpan s := by
  refine w.span.trans (add_le_add_right ?_ _)
  unfold reachSpan
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (by have := Frontier.reach_modulus s; omega : 11000000000 ≤ 10000000*s.Q)

theorem scan (h : i ≤ 120) (t' : t ≤ b) :
    Column A ((ray s y j).place i) (startRim s a) t := by
  have d := (w.columns i h).short t'
  have e : a ≤ startRim s a := le_self_add
  exact {d with ready := d.ready.trans e, check := fun _ h => d.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => d.other side _ ⟨e.trans h.1,h.2⟩}

theorem soon (t' : t ≤ b) : t ≤ startRim s a+reachSpan s :=
  (t'.trans w.short).trans (add_le_add_left (show a ≤ startRim s a from le_self_add) _)

theorem nonrise (d : ClearClock p q) :
    Cooling p (ray s y j) (startRim s a) b 120 := by
  intro i h u v t g stop f alive
  have c := w.columns i h
  have l := (warmRim s a).1.trans t
  have k := w.see i h u ⟨le_self_add.trans l.le,g.trans stop⟩
  rw [← c.high] at l
  exact c.held_nonrise d l g stop f alive k w.short

theorem back :
    Gap15.near A ((ray s y j).place i) j = (ray s y j).place (i+1) := by
  unfold Gap15.near
  rw [(w.columns 0 (by decide)).width]
  cases j <;> simp [ray,Ten.shift,sign] <;> ring

theorem aheadAt :
    Gap15.near A ((ray s y j).place (i+1)) (!j) = (ray s y j).place i := by
  rw [← w.back]
  exact back_site _ _ _

theorem fromInside (cnt : i ≤ 120)
    (d : Protocol p) (done : t ≤ b)
    (birth : Taken A ((ray s y j).place i) (startRim s a) t o u v k) : k = j := by
  have parent := birth.parent d.table (w.scan cnt done)
  have z := (birth.grant.issued (birth.kept v ⟨le_rfl,birth.latest⟩).2 d.heal).2.2.1
  have e := z.2.2.1
  change directionOK k (p.repair _).toActor.toCell at e
  rw [p.actor] at e
  exact w.geometry.side cnt (w.columns i cnt).width parent e

/-- The donor of a member has its color. -/
theorem parentHue (cnt : i ≤ 120) (done : t ≤ b)
    (e : Taken A ((ray s y j).place i) (startRim s a) t o u v j) :
    (atCell A ⟨(ray s y j).place (i+1),u⟩).color = (atCell A ⟨(ray s y j).place i,t⟩).color := by
  have h := taken_hue w.stable (w.scan cnt done) e (w.soon done)
  rwa [w.back] at h

theorem debit (d : Protocol p) (clk : ClearClock p Boundary.clearDelay) (cnt : i ≤ 120) (done : t ≤ b)
    (e : Taken A ((ray s y j).place i) (startRim s a) t o u v j) :
    levelAt p (ray s y j) i t = levelAt p (ray s y j) (i+1) u+1 := by
  have late : a < v := (le_self_add.trans_lt e.first).trans e.prior
  have price := e.price (w.scan cnt done) d clk
  have no : t < v+(Boundary.clearDelay:Time)*s.low :=
    (done.trans w.span).trans_lt (add_lt_add late (beforeRelease s))
  rw [w.back] at price
  exact price.resolve_right no.not_ge

theorem origin (d : Protocol p) (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A) {n : ℕ}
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

theorem classify (d : Protocol p) (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
    (cap : i ≤ 75) (first : startRim s a < t) (done : t ≤ b)
    (mem : tinted A c o ((ray s y j).place i) t) :
    ∃ k, Kin p c (ray s y j) o (startRim s a) i t k := by
  obtain ⟨k,h⟩ := w.origin d clk orders (n:=healSpan) (by rw [show healSpan=43 by decide]; omega)
    first done (load_bound p _) mem.1
  exact ⟨k,h,mem.2⟩

/-- An unbroken column which ends as a member of the color c was
such a member at all the dates after the warm-up. -/
theorem oldMember (d : Protocol p) (cnt : i ≤ 120)
    (early : beginRim s a ≤ u) (past : u ≤ t) (done : t ≤ b)
    (member : tinted A c o ((ray s y j).place i) t)
    (whole : Column.unbroken A ((ray s y j).place i) (startRim s a) t) :
    tinted A c o ((ray s y j).place i) u := by
  let x := (ray s y j).place i
  have h := initial_segment (w.scan cnt done) d.table whole member.1
    ((warmRim s a).2.trans_le early) past
  have col := w.columns i cnt
  have before := ((warmRim s a).1.trans (geared s a)).trans_le early
  have au := le_self_add.trans before.le
  have seen := w.see i cnt u ⟨au,past.trans done⟩
  have seen' := w.see i cnt t ⟨au.trans past,done⟩
  rw [← col.high] at before
  obtain ⟨hold⟩ := h.history col before done seen w.short
  have hue : (atCell A ⟨x,u⟩).color = c := (flows w.stable hold).trans member.2
  refine ⟨?_,hue⟩
  by_cases mem : (atCell A ⟨x,u⟩).kind = .member
  · exact (h.current col d.table before done seen' seen mem).1
  have old := hold.old d.table mem member.1.2
  exact (w.older i cnt u ⟨(geared s a).le.trans early,past.trans done⟩
    (h.colony col d.table before done seen') hue
    ⟨h.2.2 _ ⟨le_rfl,past⟩,mem,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim

theorem priorOrGift (d : Protocol p) (clock : ClearClock p Boundary.clearDelay) (k : i ≤ 75)
    (early : beginRim s a ≤ u) (upto : t ≤ b)
    (h : Kin p c (ray s y j) o (startRim s a) i t q) :
    family p c (ray s y j) o (startRim s a) i q u t ∨
    ∃ v, v < t ∧ u < v+s.high ∧
      Kin p c (ray s y j) o (startRim s a) (i+1) v q ∧
      (p.repair (A.h ((ray s y j).place (i+1)) v)).decaying = false := by
  have cnt : i ≤ 120 := by omega
  obtain ⟨h,hue⟩ := h
  cases h with
  | old date mem whole =>
    left
    intro z h
    have was := w.oldMember d cnt (early.trans h.1) h.2 upto ⟨mem,hue⟩ whole
    exact ⟨.old ((geared s a).trans_le (early.trans h.1)) was.1
      (fun t r => whole t ⟨r.1,r.2.trans h.2⟩),was.2⟩
  | @child _ q _ v z e fix broken price prev =>
    have from₀ := w.parentHue cnt upto e
    rcases lt_or_ge u z with l|l
    · have moved := (e.grant.issued (e.kept z ⟨le_rfl,e.latest⟩).2 d.heal).2.2.1
      rw [show (ray s y j).side = j from rfl,w.back] at moved
      have ready := e.early
      rw [(w.columns i cnt).high] at ready
      exact Or.inr ⟨v,e.prior.trans_le e.latest,l.trans ready,⟨prev,from₀.trans hue⟩,moved.2.2.2.2.1⟩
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
    refine ⟨.child piece fix intact ?_ prev,?_⟩
    · exact w.debit d clock cnt (h.2.trans upto) piece
    exact ((w.parentHue cnt (h.2.trans upto) piece).symm.trans from₀).trans hue

theorem outer (law : Table A)
    (cnt : i+1 ≤ 75) (start : beginRim s a ≤ t) (done : t ≤ b)
    (act : tinted A c o ((ray s y j).place (i+1)) t)
    (bond : siblings (atCell A ⟨(ray s y j).place (i+1),t⟩)
      (atCell A ⟨(ray s y j).place i,t⟩) (!j)) :
    tinted A c o ((ray s y j).place i) t := by
  let r := ray s y j
  have hue : (atCell A ⟨r.place i,t⟩).color = c := by
    have eq : (atCell A ⟨r.place (i+1),t⟩).color = (atCell A ⟨r.place i,t⟩).color := bond.2.2.2.1
    exact eq.symm.trans act.2
  have hot := (geared s a).trans_le start
  have late := (warmRim s a).1.trans hot
  have real (n : ℕ) (l : n ≤ 120) (live : (atCell A ⟨r.place n,t⟩).kind.live) :
      Twelve.legal (atCell A ⟨r.place n,t⟩).toHead :=
    (w.columns n l).legal law (by rw [(w.columns n l).high]; exact late) live
      (w.see n l _ ⟨le_self_add.trans late.le,done⟩)
  have adj := real _ (by omega) bond.1
  have peer := real _ (by omega) bond.2.1
  have edge := (w.geometry.inner (by omega) act.1).2 (Nat.succ_pos _)
  have eq := (same_colony bond).mpr edge
  have pos : r.place i = neighborSite s (r.place (i+1)) (!j) := by
    have x := w.aheadAt (i:=i)
    rw [Gap15.near,(w.columns 0 (by decide)).width] at x
    refine x.symm.trans ?_
    cases j <;> simp [Ten.shift,neighborSite,sign,sub_eq_add_neg,r]
  have aligned : Twelve.colony (r.place i) (atCell A ⟨r.place i,t⟩).toHead = o := by
    refine Eq.trans ?_ (((placed _ _ adj).1 act.1.2).trans act.1.1)
    have h := (adjacent_colony (r.place (i+1)) _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.1.2 adj peer edge bond).resolve_right
    (w.older _ (by omega) t ⟨hot.le,done⟩ aligned hue)
  exact ⟨⟨((placed _ _ peer).1 good).symm.trans aligned,good⟩,hue⟩

end Tests

def gone (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a b u : Time) (q : ℕ) :=
  ∀ k < q, ∀ i t, u ≤ t → t ≤ b → ¬Kin p c r o (startRim s a) i t k

theorem gone.restrict {r : Rim} (e : gone p c r o a b u q)
    (l : u ≤ v) (m' : m ≤ q) : gone p c r o a b v m :=
  fun k h i t p => e k (h.trans_le m') i t (l.trans p)

namespace Tests
variable (w : Tests A c o y j a b) (d : Protocol p)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
include w

theorem leastClass (d : Protocol p) (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
    (clear : gone p c (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Kin p c (ray s y j) o (startRim s a) (i+1) t q) :
    anyExposed (rimRead p (ray s y j) (i+1) t) ∨
    (Kin p c (ray s y j) o (startRim s a) i t q ∧
      Fourteen.higher (rimRead p (ray s y j) (i+1) t)) := by
  have at₀ := here.current.2
  have h := here.1.distance.1.trans limit
  have start := warm.trans now.1
  have eligible := (w.geometry.inner (by omega) at₀.1).2 (Nat.succ_pos i)
  rcases pressure_or_bond p at₀.1 eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.classify d clk orders (by omega)
    ((geared s a).trans_le start) now.2 act
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise clk) here.1 same.1 limit now.2).resolve_left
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

theorem service (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (k : i ≤ 75) (warm : beginRim s a ≤ u) (done : t ≤ b)
    (h : family p c (ray s y j) o (startRim s a) i q u t) :
    ServiceArc p ((ray s y j).place i) u t := by
  have bound : i ≤ 120 := by omega
  have col := w.columns i bound
  exact ⟨col.ground,col.high,law,clk.active,fun z d => (h z d).current.2.1.2,
    fun z d => w.see i bound z
      ⟨(show a ≤ beginRim s a from le_self_add).trans (warm.trans d.1),d.2.trans done⟩⟩

theorem markedClass (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) (clear : gone p c (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (done : t ≤ b)
    (here : Kin p c (ray s y j) o (startRim s a) (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime s (n+1) ≤ t) :
    (p.repair (A.h ((ray s y j).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.1.distance.1.trans limit
    have allowance := (markStep s u _).trans late
    have step (d : Time) (_cost : u+d+s.high+3200007*s.high ≤ t) :
        family p c (ray s y j) o (startRim s a) (i+1) q (u+d+s.high) t ∨
        ∃ v, v < t ∧ u+d+s.high < v+s.high ∧
          Kin p c (ray s y j) o (startRim s a) (i+1+1) v q ∧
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
    | have := prior.1.distance.1; omega
    | rename_i ih
      exact False.elim <| Bool.false_ne_true (open'.symm.trans
        (ih (early.le.trans done) prior (by omega) time))

theorem settledClass (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) (clear : gone p c (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (done : t ≤ b) (here : Kin p c (ray s y j) o (startRim s a) i t q) :
    family p c (ray s y j) o (startRim s a) i q v t := by
  have paid : beginRim s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift d clk (here.1.distance.1.trans limit) paid done here).resolve_right ?_
  rintro ⟨z,late,reach,older,notYet⟩
  have now : u+markTime s q ≤ z :=
    le_of_add_le_add_right ((le_self_add.trans ((markStep s u q).trans cut)).trans reach.le)
  have width := older.1.distance.1
  have ready := (add_le_add_right (markMono s (show q-(i+1)+1 ≤ q by omega)) u).trans now
  exact Bool.false_ne_true (notYet.symm.trans
    (w.markedClass d law clk orders clear limit warm (late.le.trans done) older
      (show i+1+(q-(i+1)) = q by omega) ready))

theorem recedes (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) (clear : gone p c (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬tinted A c o y v)
    (late : v+killTime s i ≤ t) (done : t ≤ b) :
    ¬Kin p c (ray s y j) o (startRim s a) i t q := by
  have uv := (le_self_add.trans cut : u ≤ v)
  induction i generalizing t with
  | zero =>
    intro h
    have g := w.settledClass d law clk orders clear limit warm cut done h
    have act := (g v ⟨le_rfl,le_self_add.trans late⟩).current.2
    exact miss (by simpa [ray] using act)
  | succ i ih =>
    intro h
    have pos := h.1.distance.1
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

theorem extinct (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) (clear : gone p c (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬tinted A c o y v) :
    gone p c (ray s y j) o a b (v+killTime s q) (q+1) := by
  intro m less i t past done h
  rcases (Nat.le_of_lt_succ less).lt_or_eq with l|l
  · exact clear _ l i t (le_self_add.trans (cut.trans (le_self_add.trans past))) done h
  subst m
  have time : v+killTime s i ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1.distance.1)
      (show 0 ≤ 6000*s.high from zero_le)) _).trans past
  exact w.recedes d law clk orders clear limit warm cut miss time done h

end Tests

end
end Gacs.Paper.Seventeen.Locus.Tint
