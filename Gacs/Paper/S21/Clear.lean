module

public import Gacs.Paper.S21.Rectangle

/-! Consumer B. Transfer the count of
restoration tests to the precise open-left
physical time window used by 21.4 and 21.8. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {n t X Y : ℕ} {a : ℤ} {w : Sample b}

/-- Every integer site in a run of X
bodies belongs to one of the X bodies,
including arbitrary negative translations. -/
theorem locate {u : ℕ} {x : ℤ} (p : 0 < u) (h : a ≤ x)
    (l : x < a + (X:ℤ)*u) :
    ∃ i < X, Restore.slab u (a + i*(u:ℤ)) x := by
  let z := x-a
  have b : 0 < (u:ℤ) := by exact_mod_cast p
  have j := Int.ediv_nonneg (show 0 ≤ z by unfold z; omega) b.le
  have q := Int.ediv_lt_of_lt_mul b (show z < (X:ℤ)*u by unfold z; omega)
  refine ⟨(z/u).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg j,mul_comm _ (u:ℤ)]
  have d := Int.emod_nonneg z b.ne'
  have k := Int.emod_lt_of_pos z b
  have e := Int.mul_ediv_add_emod z u
  unfold Restore.slab
  dsimp [z] at *
  omega

/-- A physical date lies in its
backwards-indexed slot. The past
endpoint is excluded, the observation
date is included. -/
theorem slot {r u : ℝ} (p : 0 < u) (h : r ≤ t) (l : (t:ℝ) < r+Y*u) :
    ∃ i < Y, Ten.run u (-(t:ℝ)+i*u) (-r) := by
  let z := (t:ℝ)-r
  have d : 0 ≤ z/u := div_nonneg (sub_nonneg.mpr h) p.le
  have e : z/u < Y := (div_lt_iff₀ p).mpr (by unfold z; linarith)
  refine ⟨⌊z/u⌋₊,(Nat.floor_lt d).mpr e,?_⟩
  have k := (le_div_iff₀ p).mp (Nat.floor_le d)
  have g := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (z/u))
  unfold Ten.run
  unfold z at *
  constructor <;> linarith

def clear (b : Bottom) (n : ℕ) (a : ℤ) (t X Y : ℕ) (w : Sample b) :=
  ∀ x, a ≤ x → x < a + (X:ℤ)*B b.plan.R n → ∀ r : Time,
    r ≤ t → (t:Time) < r+Y*(upper b.plan.R n:Time) →
      Ten.point x r ∉ scars b n w

/-- Absence of hits in the preselected
tiles implies no damage in the full
rectangle, including nonintegral dates
and every occupied grid boundary. -/
theorem undamaged (h : w ∉ rectangle b n a t X Y) : clear b n a t X Y w := by
  intro x k g r u v bad
  have m := scales_pos b.plan.large n
  obtain ⟨i,d,y⟩ := locate m.1 k g
  obtain ⟨j,e,z⟩ := slot (r := (r:ℝ)) (Y := Y)
    (show 0 < (upper b.plan.R n:ℝ) by exact_mod_cast m.2.2)
    (show (r:ℝ) ≤ t by exact_mod_cast u) (by exact_mod_cast v)
  apply h
  unfold rectangle
  refine Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr d,Finset.mem_range.mpr e⟩,?_⟩
  exact ⟨Ten.point x r,⟨y,z⟩,bad⟩

end
end Gacs.Paper.SelfOrg
