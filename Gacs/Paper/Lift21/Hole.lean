module

public import Gacs.Paper.Lift21.Boxes

/-! C → B. The F₂ alternative on pp.216–217 yields the tile-level input needed at the start of 21.12. All spacings are physical integer distances. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ) (a : ℤ)

/-- Every body wholly in the inner strip is in a tested interval.
The last test covers all bodies at the right end, including runs
whose first site is not an aligned multiple of the width. -/
theorem tiled {y : ℤ} (l : roomL f n a ≤ y)
    (r : y + (B f.R n:ℤ) ≤ roomR f n a) :
    ∃ x ∈ centers f n a, x ≤ y ∧ y + (B f.R n:ℤ) ≤ x + span f n := by
  have p := (scales_pos f.large n).1
  have xle : X f n ≤ widthCount f n := Nat.sub_le _ _
  have xge : C₁ ≤ X f n := by
    have d := (base_factors f.large n).1
    have e := f.large
    norm_num [X,widthCount,C₁,C₂,Twelve.span₀]
    omega
  have e := extent f n a
  have two : 2*(B f.R n:ℤ) ≤ span f n :=
    mul_le_mul_of_nonneg_right (by decide : (2:ℤ) ≤ (C₁:ℤ)) (by positivity)
  obtain ⟨i,g,s,t⟩ := locate (X := X f n) p l (by omega)
  by_cases k : roomL f n a + (i:ℤ)*B f.R n + span f n ≤ roomR f n a
  · refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (g.trans_le xle), rfl⟩,k⟩,s,?_⟩
    omega
  · have last : roomL f n a + (↑(X f n-C₁:ℕ):ℤ)*B f.R n + span f n = roomR f n a := by
      rw [Nat.cast_sub xge,sub_mul]
      unfold span
      omega
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨X f n-C₁, Finset.mem_range.mpr ((Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < C₁) xge) (by decide : 0 < C₁)).trans_le xle), rfl⟩,
      last.le⟩,?_,?_⟩ <;> omega

/-- The possible uncovered interval is strictly shorter than
one third of the next body even after charging seven lower spans. -/
theorem thin (hf : Ready f) :
    21 * span f n < (B f.R (n+1):ℤ) := by
  have h := (base_factors f.large n).1
  have k : 21*C₁ < Q f.R n :=
    lt_of_lt_of_le (by decide : 21*C₁ < 2*SelfOrg.cost) (hf.large.trans h)
  have z := Nat.mul_lt_mul_of_pos_right k (scales_pos f.large n).1
  unfold span
  rw [← mul_assoc,show B f.R (n+1) = B f.R n * Q f.R n from rfl,mul_comm (B f.R n)]
  exact_mod_cast z

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)

/-- Actual lower tiles outside one short interval meet the
germ-level color condition. No assertion about rewriting a
realized history within the exception is needed here. -/
def prepared (w : Sample b) :=
  ∃ lo hi : ℤ, lo ≤ hi ∧ hi-lo ≤ 7*span b.plan n ∧ 3*(hi-lo) < B b.plan.R (n+1) ∧
    ∀ y, roomL b.plan n a ≤ y → y+(B b.plan.R n:ℤ) ≤ roomR b.plan n a →
      (y+(B b.plan.R n:ℤ) ≤ lo ∨ hi ≤ y) →
        germBlue u w m.msg n (start b.plan n) y

/-- Without the separated pair event every failed tile in
the protected interior lies near one failed test. If no test
failed we can take the exceptional interval to be empty. -/
theorem except_one (hf : Ready b.plan) {w : Sample b}
    (d : w ∉ pairEvent n a m u) : prepared n a m u w := by
  have p := (scales_pos b.plan.large n).1
  have l : 0 ≤ span b.plan n := by unfold span; positivity
  have t := thin b.plan n hf
  by_cases h : ∃ x ∈ centers b.plan n a, w ∈ poor m u n x
  · obtain ⟨x,k,e⟩ := h
    refine ⟨x-3*span b.plan n,x+4*span b.plan n,by omega,by omega,by omega,?_⟩
    intro y g z v
    obtain ⟨j,q,lo,hi⟩ := tiled b.plan n a g z
    have s : 3*span b.plan n ≤ |x-j| := by
      rw [le_abs]
      omega
    have r : (x,j) ∈ pairs b.plan n a :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨k,q⟩,s⟩
    have good : whole u w m.msg n (start b.plan n) j :=
      by_contra fun bad => d ⟨(x,j),r,e,bad⟩
    exact good y lo hi
  · refine ⟨0,0,by omega,by omega,by omega,?_⟩
    intro y g z _
    obtain ⟨j,q,lo,hi⟩ := tiled b.plan n a g z
    have good : whole u w m.msg n (start b.plan n) j :=
      by_contra fun bad => h ⟨j,q,bad⟩
    exact good y lo hi

end
end Gacs.Paper.Lift21
