module

public import Gacs.Paper.Frontier.CradleYoung

/-! In the physical observation area even a full cohort at an arbitrary clock phase needs enough elapsed time for a backwards ballot inspection. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Nineteen Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem blanket (R : Rise p δ) (near : |o-R.x| ≤ 207*Lift21.big p.plan R.n) (date : byStart R b) :
    cone (lower R) o (5400*(lower R).s.Q) b := by
  let s := (lower R).s
  have ratio : (s.Q:ℤ)*s.B = s.next.B := by exact_mod_cast (limits s).1.symm
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have step : (s.B:ℤ) ≤ s.next.B := by
    rw [←ratio]
    exact le_mul_of_one_le_left pos.le (by exact_mod_cast (show 1 ≤ s.Q by
      have := (stages s).1; omega))
  intro y bound
  have reach : |y-o| ≤ 5400*(s.next.B:ℤ) := by
    rw [←ratio,←mul_assoc]
    change |y-o| ≤ ((5400*s.Q:ℕ):ℤ)*(s.B:ℤ) at bound
    simpa using bound
  change |o-R.x| ≤ 207*(s.next.B:ℤ) at near
  refine Reach.paidGuard (j:=lower R) (y:=y) (t:=b) ?_ _ (by simp)
  intro z dist v high _
  change |z-y| ≤ 9*(s.B:ℤ) at dist
  rw [abs_le] at dist reach near
  have long : Eleven.upper p.plan.R R.n ≤ Eleven.upper p.plan.R (R.n+1) :=
    Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large R.n; omega)
  apply R.localInput.clean z _ _ v _ _
  · change R.x-Lift21.guard*(s.next.B:ℤ) ≤ z
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · change z < R.x+(Lift21.guard+2:ℤ)*s.next.B
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact high.trans (add_le_add date (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long) zero_le))
  exact (show (Lift21.endDate p.plan R.n:Time) <
    Lift21.Ysize p.plan R.n*(Eleven.upper p.plan.R R.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan R.n).trans_le le_add_self

theorem memberLag (R : Rise p δ) (budget : funded (lower R).s)
    (init : (lower R).startBirth) (near : |o-R.x| ≤ 207*Lift21.big p.plan R.n)
    (date : byStart R b) (mem : ((lower R).data o b).kind = .member) :
    1200*((lower R).s.Q:Time)*(lower R).s.high < b := by
  let r := lower R
  change funded r.s at budget
  change (r.data o b).kind = .member at mem
  have size := (stages r.s).1
  have big : 5400*r.s.Q+1 < r.s.U := by
    have paid := budget.cover
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  by_contra! small
  have early : b < ((5400*r.s.Q+1:ℕ):Time)*r.s.low := calc
    _ ≤ 1200*r.s.Q*r.s.high := small
    _ = 600*r.s.Q*(2*r.s.high) := by ring
    _ ≤ 600*r.s.Q*(3*r.s.low) := mul_le_mul_of_nonneg_left (limits r.s).2.2.2.2 zero_le
    _ = ((1800*r.s.Q:ℕ):Time)*r.s.low := by push_cast; ring
    _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) (limits r.s).2.2.1
  have alive : r.present o b := (p.present _ _).mpr (by change (r.data o b).kind ≠ .vac; rw [mem];decide)
  have h := young r init big (blanket R near date) early alive (by rw [mem];decide)
  exact Kind.noConfusion (mem.symm.trans h.1)

theorem birthLag : BirthLagGoal := by
  intro p δ R o b r budget init near date witness
  have size := (stages r.s).1
  have mem : (r.data (Nineteen.place r.s o 0) b).kind = .member :=
    (witness.2 0 (show 0 < r.s.Q by omega)).2
  simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] at mem
  exact memberLag R budget init (near.trans (by unfold Lift21.big;omega)) date mem

end
end Gacs.Paper.Frontier.Cradle.Splice

