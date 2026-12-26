module

public import Wait.WindowLate

/-! CLAUDE_1, 22 December 2026. §§10.2, 19.5, 20.2. One strike soon after a first capture leaves
everything before it dry. The bound uses only the island containing the strike, so neither a switch
nor the date of the outer guard matters. The clock statements `youngAt` and `lag` are the lab's. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u w s : Time} {x y : ℤ}

/-- A strike after the first capture, no later than two upper periods. -/
structure Struck (e : j.RecoveryWindow) (y : ℤ) (t : Time) : Prop where
  after : e.u < t
  soon : t ≤ e.u+2*j.s.next.high+3*j.s.high
  hit : hitAt j.s j.L j.h e.y e.a false y t

/-- Every bad cell within five upper widths and periods belongs to the same island. -/
theorem Struck.near (h : Struck e y t) (d : |y-x| < Ten.grip (j.s.next.B:ℤ))
    (left : t < s+5*j.s.next.high) (right : s < t+5*j.s.next.high)
    (bad : j.h x s ∈ j.L.L.bad) : |y-x| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s t s := by
  let U := Eleven.size j.s.plan.large (j.s.n+1)
  let V := Eleven.size j.s.plan.large j.s.n
  let D := Ten.damage j.L.L.bad j.h
  have m : ¬marked j.s j.L j.h y t := fun k =>
    e.guarded t h.hit.2.1 ⟨y,h.hit.1,(marked_iff j.r j.h y t).mpr k⟩
  have miss : ¬∀ W, Ten.Island V U D W → Ten.point y t ∉ W :=
    fun k => m (Ten.lift_boot ⟨(Ten.damage_iff ..).mpr h.hit.2.2,k⟩)
  push Not at miss
  obtain ⟨W,island,member⟩ := miss
  have touched : Ten.link U (Ten.point y t) (Ten.point x s) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y x ∧
      Ten.within (5*(j.s.next.high:ℝ)) (-(t:ℝ)) (-(s:ℝ))
    refine ⟨by rw [abs_lt] at d; unfold Restore.near;omega,?_⟩
    rify at left right
    constructor <;> linarith only [left,right]
  have same := (Ten.far_iff _ _ _).mp island.2.2 _ member _ ((Ten.damage_iff ..).mpr bad) touched
  have place := Ten.island_span island member same
  have date := (Ten.close_bounds (Ten.island_close island member same)).2
  constructor
  · change Restore.near (12*(j.s.B:ℤ)) y x at place
    unfold Restore.near at place
    rw [abs_lt];omega
  change Ten.within (15*(j.s.high:ℝ)) (-(t:ℝ)) (-(s:ℝ)) at date
  unfold Twenty.narrow
  obtain ⟨a,b⟩ := date
  rw [abs_lt]
  constructor <;> linarith only [a,b]

/-- The capture itself was clean and the strike came later, so the central band has no earlier hit. -/
theorem Struck.past (h : Struck e y t) (cap : captures j.r j.h e.y e.u)
    (point : x ∈ Ten.I j.s.next.B e.y false) (before : s ≤ e.u)
    (left : t < s+5*j.s.next.high) : j.h x s ∉ j.L.L.bad := by
  intro bad
  have d : |y-x| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Ten.grip
    have a := Ten.in_I.mp h.hit.1
    have b := Ten.in_I.mp point
    simp only [Bool.false_eq_true,ite_false] at a b
    rw [abs_lt];omega
  have close := (abs_lt.mp (h.near d left
    ((before.trans_lt h.after).trans_le le_self_add) bad).2).2
  apply cap.1.2.1 x point s (before.trans le_self_add) _ bad
  have fee (h : Time) : 15*h ≤ Fifteen.splitT Fifteen.paidIsland h := by
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,p,b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine lt_of_lt_of_le (h.after.trans ?_) (add_le_add_right (fee j.s.high) s)
  rw [← NNReal.coe_lt_coe]
  push_cast
  linarith only [close]

/-- One ancestral search at capture, with all local searches available strictly before it. -/
structure BackArc (e : j.RecoveryWindow) : Prop where
  far : ∃ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.y i) e.u
  strip : ∀ t, t+3*j.s.high ≤ e.u → e.u ≤ t+reachSpan j.s →
    ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.y i) t

theorem Struck.backArc (h : Struck e y t) (cap : captures j.r j.h e.y e.u) : BackArc e := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Gap15.affordable room))
  have extra : reachSpan j.s+6*j.s.high ≤ j.s.next.high := (inside_full j.s).trans cost
  have soon := h.soon
  have direct {i : ℕ} (on : i < j.s.Q) {z : ℤ}
      (h : 100*|z-Nineteen.place j.s e.y i| ≤ 9*(j.s.next.B:ℤ)) :
      z ∈ Ten.I j.s.next.B e.y false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) h
  constructor
  · obtain ⟨i,on,safe⟩ := farEnd j.s e.y y
    refine ⟨i,on,?_⟩
    intro z near w date time bad
    have a := Ten.in_I.mp h.hit.1
    have b := Ten.in_I.mp (direct on near)
    simp only [Bool.false_eq_true,ite_false] at a b
    refine safe z near (h.near (by unfold Ten.grip;rw [abs_lt];omega) ?_ ?_ bad).1
    · rify at soon time cost extra ⊢
      have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
      have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
      linarith only [soon,time,cost,extra,p,q]
    have later := h.after
    rify at date later cost extra ⊢
    have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
    have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    linarith only [date,later,extra,p,q]
  intro v stop reach i on z near w date time
  apply h.past cap (direct on near) (date.trans stop)
  rify at soon reach time cost extra ⊢
  have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
  have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  linarith only [soon,reach,time,cost,extra,p,q]

/-- A source near the inspected endpoint cannot already be mature
during the first four dwells. Only the nearby portion of the history
is needed in this argument. -/
theorem youngAt {x y : ℤ} (e : j.RecoveryWindow) (init : j.startBirth)
    (sight : deepPast j.s j.L j.h x e.u) (small : e.u ≤ reachSpan j.s)
    (near : 25*|y-x| ≤ (j.s.next.B:ℤ)) (date : t ≤ e.u)
    (low : t ≤ 4*j.s.high) (alive : (j.data y t).kind.live) :
    (j.data y t).kind = .germ ∧ (j.data y t).core.val.age.val ≤ 6 := by
  have width : 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 210 ≤ j.s.Q from (stages j.s).1)
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have clear : FirstHue.cone j y 6 t := by
    intro z edge w when
    apply Fourteen.cover
    rintro r _ cost ⟨l,inside,bad⟩
    have dist : 100*|l-x| ≤ 9*(j.s.next.B:ℤ) := by
      change |z-y| ≤ ((6:ℕ):ℤ)*j.s.B at edge
      change l ∈ Ten.I j.s.B z true at inside
      have bound := Ten.in_I.mp inside
      simp only [ite_true] at bound
      rw [abs_le] at edge
      have before : 25*(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 25)).trans near
      have after : 25* -(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 25)).trans near
      rcases le_total 0 (l-x) with b|b
      · rw [abs_of_nonneg b];omega
      rw [abs_of_nonpos b];omega
    have span : e.u < attribSpan j.s := lt_of_lt_of_le
      (lt_add_of_le_of_pos small (by positivity : 0 < 6*j.s.high)) (inside_full j.s)
    exact sight l dist r (cost.trans (add_le_add_left (when.trans date) _))
      (span.trans_le le_add_self) bad
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have funds := (Gap15.affordable room).cover
  unfold lossJ budgetJ at funds
  rw [show attribUnits = 846302829 by decide] at funds
  have n := (stages j.s).1
  have early : t < ((6+1:ℕ):Time)*j.s.low := by
    have rate := (limits j.s).2.2.2.2
    have wait := (limits j.s).2.2.1
    norm_num
    rw [← NNReal.coe_le_coe] at rate low
    rw [← NNReal.coe_lt_coe] at wait ⊢
    push_cast at rate low wait ⊢
    linarith only [low,rate,wait]
  have present : j.present y t := ((Assembly.receiver.design g).present _ _).mpr alive.1
  exact Cradle.Splice.young j init (by omega) clear early present alive

/-- Trace one late member back at most 4% of the colony. Either it
was already a member by dwell four or an early cell would need enough
age to finish in the short elapsed time. -/
theorem lag (init : j.startBirth) (cap : captures j.r j.h e.y e.u) (arc : BackArc e) :
    1200*(j.s.Q:Time)*j.s.high < e.u := by
  have row : cohort j.r j.h e.y e.u := cap.1.2.2
  obtain ⟨i,on,clear⟩ := arc.far
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have funds := Gap15.affordable room
  have paid := funds.cover
  unfold lossJ budgetJ at paid
  rw [show attribUnits = 846302829 by decide] at paid
  have size := (stages j.s).1
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  by_contra! early
  have span : e.u ≤ reachSpan j.s := early.trans (by
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)
  have nonmember (y : ℤ) (near : 25*|y-Nineteen.place j.s e.y i| ≤ (j.s.next.B:ℤ)) (w : Time)
      (date : w ≤ e.u) (low : w ≤ 4*j.s.high) :
      (j.data y w).kind ≠ .member := by
    intro yes
    have germ := youngAt e init clear span near date low (by rw [yes];decide)
    exact Kind.noConfusion (yes.symm.trans germ.1)
  have floor : 4*j.s.high < e.u := by
    by_contra! l
    exact nonmember (Nineteen.place j.s e.y i) (by rw [sub_self,abs_zero,mul_zero];omega) _ le_rfl l (row.2 i on).2
  have first : 2*j.s.high ≤ e.u := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor.le
  have g₀ : Search j.s j.L j.h (Nineteen.place j.s e.y i) (2*j.s.high) e.u :=
    ⟨clear,le_rfl,span.trans le_add_self⟩
  have stamped := j.at_stamp funds on row clear g₀.old first g₀.span
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground clear g₀.old g₀.span
  obtain ⟨k,old⟩ := rooted (j.protocol funds) j.clearClock j.orders scan stamped first g₀.span
  have near := k.inside g₀.span
  have root := (scan k.old.x near).short k.dates.2
  by_cases soon : k.old.t ≤ 4*j.s.high
  · exact nonmember _ near _ k.dates.2 soon k.mem.2
  have later := (not_le.mp soon).le
  have past : 2*j.s.high+j.s.high < 4*j.s.high := by rify at pos ⊢;linarith
  have h := initial_segment root (j.table funds) old k.mem past later
  have seen := j.see g₀ near (t:=4*j.s.high) (le_self_add.trans past.le) floor.le
  have live := h.2.2 (4*j.s.high) ⟨le_rfl,later⟩
  have age := (youngAt e init clear span near floor.le le_rfl live).2
  obtain ⟨calls⟩ := h.history root past le_rfl seen (k.dates.2.trans g₀.span)
  have price := calls.old (j.table funds) (nonmember _ near _ floor.le le_rfl) k.mem.2
  change j.s.U-1 ≤ (j.data k.old.x (4*j.s.high)).core.val.age.val + calls.n at price
  have count : calls.n ≤ 15000000*j.s.Q := calls.charges
  omega


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Struck.backArc
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.lag
