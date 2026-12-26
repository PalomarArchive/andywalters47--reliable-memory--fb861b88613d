module

public import Gacs.Paper.Amplifier.Patch

/-! Consumer E, reduction of the hit
exception in the predictable harvest to
a clean interval in the history actually
read by the Randomize rule. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ) (x : ℤ) (a : Time)

/-- The fixed charge reaches eight
lower periods beyond the final possible
upper switch of the guarded pair. -/
theorem enough_time :
    (a:ℝ)+2*upper f.R (n+1)+8*upper f.R n ≤ endAt f n a := by
  have d := (base_factors f.large n).2
  have e := collar f n
  have k : 9*(f.R*Q f.R n) ≤ U f.R n := by
    rw [U,mul_comm 9]
    exact (Nat.mul_le_mul_left _ d).trans (Nat.le_add_right _ _)
  have g : 2*hiFactor f.R n+8 ≤ 6+3*U f.R n := by
    rw [(period_factors f.large n).2]
    have := Nat.le_mul_of_pos_left (Q f.R n) (show 0 < f.R by have := f.large; omega)
    omega
  have p : (2*(hiFactor f.R n:ℝ)+8)*upper f.R n ≤
      (6+3*(U f.R n:ℝ))*upper f.R n := by exact_mod_cast Nat.mul_le_mul_right _ g
  rw [endAt,upper,Nat.cast_mul]
  linarith

def freshCore (b : Bottom) (n : ℕ) (x : ℤ) (a : Time) (w : Sample b) :=
  ∀ y, x-9*B b.plan.R n ≤ y → y < x+B b.plan.R (n+1)+9*B b.plan.R n →
    ∀ t : Time, a+6*(upper b.plan.R n:Time) < t →
      t ≤ a+2*(upper b.plan.R (n+1):Time)+8*upper b.plan.R n →
      Ten.point y t ∉ scars b n w

variable {b : Bottom} {w : Sample b}

/-- If no paid lower tile was hit, the
entire colony and both side reserves are
clear at every real time after the short
initial guard through the copying date. -/
theorem fresh_core (k : w ∉ hitWork b n (patch b.plan n x a).locations) :
    freshCore b n x a w := by
  intro y l r t d h e
  have g := (scales_pos b.plan.large n)
  obtain ⟨i,j,p⟩ := locate (X := Q b.plan.R n+18) g.1 l (by
    rw [B,Nat.cast_mul] at r
    push_cast
    rw [add_mul,mul_comm (Q b.plan.R n:ℤ)]
    omega)
  have h₁ : (t:ℝ) ≤ endAt b.plan n a := by
    refine le_trans ?_ (enough_time b.plan n a)
    exact_mod_cast h
  have h₂ : endAt b.plan n a < t + (3*(U b.plan.R n:ℝ))*upper b.plan.R n := by
    have g : (a:ℝ)+6*(upper b.plan.R n:ℝ) < t := by exact_mod_cast d
    unfold endAt
    linarith
  let u : ℝ := upper b.plan.R n
  have v : 0 < u := by unfold u; exact_mod_cast g.2.2
  let z := (endAt b.plan n a-(t:ℝ))/u
  have nz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h₁) v.le
  have q : ⌊z⌋₊ < 3*U b.plan.R n := (Nat.floor_lt nz).mpr
    ((div_lt_iff₀ v).mpr (by push_cast; exact sub_lt_iff_lt_add'.mpr h₂))
  have left : ↑⌊z⌋₊ * u ≤ endAt b.plan n a-(t:ℝ) := (le_div_iff₀ v).mp (Nat.floor_le nz)
  have right : endAt b.plan n a-(t:ℝ) < (↑⌊z⌋₊+1)*u :=
    (div_lt_iff₀ v).mp (Nat.lt_floor_add_one z)
  have z₀ : (i,⌊z⌋₊) ∈ patchIndex b.plan n := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr j,Finset.mem_range.mpr q⟩
  apply k
  refine ⟨_,Finset.mem_image_of_mem _ z₀,Ten.point y t,⟨p,?_⟩,e⟩
  change Ten.run u (-endAt b.plan n a+↑⌊z⌋₊*u) (-(t:ℝ))
  unfold Ten.run
  constructor <;> linarith

end
end Gacs.Paper.SelfOrg
