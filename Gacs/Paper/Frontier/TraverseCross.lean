module

public import Gacs.Paper.Frontier.TraverseStop

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)

/-- When the final observation reaches x, a contact toward x
brackets x at one time. Separation supplies the far inequality. -/
theorem bracket (here : |z-x| < (B₀:ℤ)) (meet : ∀ i, encounter j z i a t) :
    ∃ r ∈ Set.Icc a t, meeting p.orbit j.w j.n x r := by
  let i := decide (z ≤ x)
  obtain ⟨r,day,on,q,side,up⟩ := meet i
  have legal : Gacs.Paper.separated j.M.L.vacancy j.M.B (atTime j.h r) := j.ground.regular.legal r
  have back := legal _ _ up on
  have forth := legal _ _ on up
  rw [abs_lt] at here
  refine ⟨r,day,?_⟩
  by_cases zx : z ≤ x
  · simp [i,zx,Ten.nearSide] at side
    refine ⟨z,q,_,_,zx,?_,?_,j.display.mpr ⟨on,rfl⟩,j.display.mpr ⟨up,rfl⟩⟩
    · omega
    change q-z < 2*(B₀:ℤ)
    omega
  simp [i,zx,Ten.nearSide] at side
  refine ⟨q,z,_,_,?_,by omega,?_,j.display.mpr ⟨up,rfl⟩,j.display.mpr ⟨on,rfl⟩⟩
  · omega
  change z-q < 2*(B₀:ℤ)
  omega

/-- Clamp one pitch toward x. This works at all offsets, including
the final fractional pitch on either side. -/
theorem stride {w D : ℤ} {k : ℕ} (pos : 0 ≤ D)
    (near : |y-x| ≤ w) (left : |y-x| ≤ ((k+1:ℕ):ℤ)*D) :
    ∃ v, |v-y| ≤ D ∧ |v-x| ≤ w ∧ |v-x| ≤ (k:ℤ)*D := by
  rw [Nat.cast_succ,add_mul,one_mul,abs_le] at left
  rw [abs_le] at near
  have nonneg : 0 ≤ (k:ℤ)*D := by positivity
  by_cases small : |y-x| ≤ D
  · refine ⟨x,?_,?_,?_⟩
    all_goals rw [abs_le] at small ⊢; omega
  rw [abs_le] at small
  rcases le_total x y with h|h
  · refine ⟨y-D,?_,?_,?_⟩ <;> rw [abs_le] <;> omega
  refine ⟨y+D,?_,?_,?_⟩ <;> rw [abs_le] <;> omega

theorem marchTo (clean : downward j.w j.n x n)
    (fill : replenish (shown p.orbit) j.w j.n)
    (fronts : Front j) (k : ℕ) (near : |y-x| ≤ W₀)
    (dist : |y-x| ≤ (k:ℤ)*B₀) (start : (n:Time) ≤ b) (late : H < b)
    (time : b+((k+1:ℕ):Time)*budget j ≤ D₀)
    (on : control (shown p.orbit) j.w j.n y b) :
    SelfOrg.crossed p.orbit j.w j.n x n := by
  induction k generalizing y b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at dist
    subst y
    simp only [zero_add,Nat.cast_one,one_mul] at time
    obtain ⟨q,loc,meets⟩ := stop clean fill fronts near start late time on
    obtain ⟨r,day,ok⟩ := bracket loc meets
    exact ⟨r,day.2.trans time,(start.trans day.1).trans le_self_add,ok⟩
  | succ k ih =>
    have lim : b+budget j+((k+1:ℕ):Time)*budget j ≤ D₀ := by
      rw [Nat.cast_succ (k+1),add_mul,one_mul,add_comm (_*_),←add_assoc] at time
      exact time
    have before := le_self_add.trans lim
    obtain ⟨w,step,loc,left⟩ := stride (Int.natCast_nonneg B₀) near dist
    obtain ⟨q,sight,meets⟩ := stop clean fill fronts near start late before on
    obtain ⟨r,day,hit⟩ := stepPitch sight step meets
    exact ih loc left (start.trans le_self_add) (late.trans_le le_self_add) lim
      (hold clean fill loc ((start.trans day.1).trans le_self_add) day.2 before
        (occupied_controls _ _ _ _ hit))

end Traverse

end
end Gacs.Paper.Frontier
