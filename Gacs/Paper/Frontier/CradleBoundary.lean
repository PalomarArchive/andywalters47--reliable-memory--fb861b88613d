module

public import Gacs.Paper.Frontier.CradleClear

/-! Supply the colour on the actual lower startup strip even before the nominal date. At the exceptional interval no colour is inferred. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem startupCap (f : Layout) (n : ℕ) :
    (start f n:Time) < ((3000+1:ℕ):Time)*Eleven.lower f.R n := by
  cases n with
  | zero => norm_num [start,rise,Eleven.lower]
  | succ n => exact FirstHue.cap f n

theorem earlySafe (input : Lift21.LocalInput r.trial p.orbit r.n x r.w)
    (dist : |y-x| ≤ 3600*Lift21.big p.plan r.n) :
    ∀ u ≤ (start p.plan r.n:Time), Fourteen.guard r.M r.h y u true := by
  have long : Eleven.upper p.plan.R r.n ≤ Eleven.upper p.plan.R (r.n+1) :=
    Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large r.n; omega)
  have le : start p.plan r.n ≤ start p.plan (r.n+1) := by
    rw [start,start,rise_succ]
    exact Nat.mul_le_mul_left _ le_self_add
  have wide : 23*B p.plan.R r.n ≤ B p.plan.R (r.n+1) := (Eleven.step p.plan.large r.n).bigW
  have pos : 0 < B p.plan.R (r.n+1) := (scales_pos p.plan.large (r.n+1)).1
  refine Reach.paidGuard (j:=r) (y:=y) ?_ _ (by simp)
  intro z near v high _
  change |z-y| ≤ 9*(B p.plan.R r.n:ℤ) at near
  rw [abs_le] at dist near
  unfold Lift21.big at dist
  apply input.clean z _ _ v _ _
  · change x-Lift21.guard*(B p.plan.R (r.n+1):ℤ) ≤ z
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · change z < x+(Lift21.guard+2:ℤ)*B p.plan.R (r.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact high.trans (add_le_add (Nat.cast_le.mpr le) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long) zero_le))
  exact (show (Lift21.endDate p.plan r.n:Time) <
    Lift21.Ysize p.plan r.n*(Eleven.upper p.plan.R r.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan r.n).trans_le le_add_self

theorem firstStill (input : Lift21.LocalInput r.trial p.orbit r.n x r.w)
    (big : 2*SelfOrg.cost ≤ p.plan.R) (init : r.startBirth)
    (dist : |y-x| ≤ 300*Lift21.big p.plan r.n) :
    Still r y (start p.plan r.n) := by
  have wide : 23*B p.plan.R r.n ≤ B p.plan.R (r.n+1) := (Eleven.step p.plan.large r.n).bigW
  refine ⟨earlySafe input (y:=y) (by unfold Lift21.big at dist ⊢;omega),?_⟩
  intro z near u earlier seen
  refine quietAt (j:=r) big init le_rfl ?_ (earlier.trans_lt (startupCap _ _)) seen
  intro w bound v order
  apply earlySafe input _ v (order.trans earlier)
  have a := abs_sub_le w z x
  have c := abs_sub_le z y x
  change |z-y| ≤ 2*(B p.plan.R r.n:ℤ) at near
  change |w-z| ≤ ((3000:ℕ):ℤ)*(B p.plan.R r.n:ℤ) at bound
  unfold Lift21.big at dist ⊢
  norm_num at bound
  omega

theorem boundary : BoundaryGoal := by
  intro p δ r x input big init
  obtain ⟨l,h,le,width,tiny,strip⟩ := input.initial
  refine ⟨l,h,le,width,tiny,?_⟩
  intro y near v past current
  have quiet := firstStill input big init near
  refine ⟨quiet.2 y (by simp) v past current,?_⟩
  intro outside
  obtain ⟨on,same⟩ := hold r big quiet past current
  have wide : 23*B p.plan.R r.n ≤ B p.plan.R (r.n+1) := (Eleven.step p.plan.large r.n).bigW
  unfold Lift21.big at near
  rw [abs_le] at near
  have blue := strip y (by
    change x-Lift21.guard*(B p.plan.R (r.n+1):ℤ) ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) (by
    change y+(B p.plan.R r.n:ℤ) ≤ x+(Lift21.guard+2:ℤ)*B p.plan.R (r.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) outside
  have ink := blue.1.2.2 y (start p.plan r.n) _ (by
    unfold SelfOrg.across
    rw [sub_self,abs_zero]
    exact (show (0:ℤ) < B p.plan.R r.n by exact_mod_cast (scales_pos p.plan.large r.n).1))
    ⟨le_rfl,by
      have h : 0 < (Eleven.upper p.plan.R r.n:Time) := by exact_mod_cast (scales_pos p.plan.large r.n).2.2
      exact lt_add_of_pos_right _ (mul_pos (by positivity) h)⟩ (r.display.mpr ⟨on,rfl⟩)
  exact same.symm.trans ((p.color r.n _).symm.trans (congrFun ink 0))

end
end Gacs.Paper.Frontier.Cradle.Splice

