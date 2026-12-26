module

public import Gacs.Paper.Amplifier.Work

/-! Consumer E, explicit work-area
choice for Randomize. Cover 3U periods
of the lower computation after a delay
of six, leaving six at both ends to pay
for each §10 translated restoration test. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ) (x : ℤ) (a : Time)

def patchIndex :=
  Finset.range (Q f.R n+18) ×ˢ Finset.range (3*U f.R n)

def endAt : ℝ := a + (6+3*(U f.R n:ℝ))*upper f.R n

def patchTile (i : ℕ × ℕ) : Ten.Point :=
  (x-9*B f.R n + i.1*(B f.R n:ℤ), -endAt f n a + i.2*(upper f.R n:ℝ))

/-- The actual colony size allows two
nine-cell side reserves and the six-cell
restoration margin inside the 10% collar. -/
theorem collar : 160 ≤ Q f.R n := by
  have g := f.large
  exact le_trans (show 160 ≤ 23^2 by norm_num)
    ((Nat.pow_le_pow_left g 2).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n+2)))

/-- The number of tests, even counting
duplicates, fits the exact §11 charge. -/
theorem patch_count :
    ((patchIndex f n).image (patchTile f n x a)).card ≤ 4 * Q f.R n * U f.R n := by
  apply Finset.card_image_le.trans
  rw [patchIndex,Finset.card_product,Finset.card_range,Finset.card_range,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := collar f n; omega)

variable {i : ℕ × ℕ}

/-- The direct upper window contains
all fresh sites of every tile's expanded
lower restoration support. -/
theorem spatial (k : i.1 < Q f.R n + 18) {y : ℤ}
    (r : Restore.margin (B f.R n) (patchTile f n x a i).1 y) :
    y ∈ Ten.I (B f.R (n+1)) x false := by
  have g := (scales_pos f.large n).1
  have p : (160:ℤ)*(B f.R n:ℤ) ≤ (Q f.R n:ℤ)*B f.R n := by
    exact_mod_cast Nat.mul_le_mul_right (B f.R n) (collar f n)
  have u : ((i.1:ℤ)+1)*B f.R n ≤ ((Q f.R n:ℤ)+18)*B f.R n := by
    exact_mod_cast Nat.mul_le_mul_right (B f.R n) k
  have l : 0 ≤ (i.1:ℤ)*B f.R n := by positivity
  rw [add_mul,add_mul] at u
  rw [Ten.in_I,B,Nat.cast_mul,mul_comm (B f.R n:ℤ)]
  simp only [Restore.margin,patchTile] at r
  simp only [Bool.false_eq_true,ite_false]
  omega

/-- Every lower restoration window lies
strictly after the chosen upper anchor and
finishes by the upper funding deadline. -/
theorem temporal (k : i.2 < 3*U f.R n) {v : Time}
    (r : Ten.around (upper f.R n) (patchTile f n x a i).2 (-(v:ℝ))) :
    a < v ∧ v ≤ a+3*(upper f.R (n+1):Time) := by
  have p := (scales_pos f.large n).2.2
  have q := collar f n
  have d : 4 ≤ f.R*Q f.R n := by
    have := Nat.le_mul_of_pos_left (Q f.R n) (show 0 < f.R by have := f.large; omega)
    omega
  have z : ((i.2:ℝ)+1)*upper f.R n ≤ (3*(U f.R n:ℝ))*upper f.R n := by
    exact_mod_cast Nat.mul_le_mul_right (upper f.R n) k
  have b : ((U f.R n:ℝ)+4)*upper f.R n ≤ (hiFactor f.R n:ℝ)*upper f.R n := by
    exact_mod_cast Nat.mul_le_mul_right (upper f.R n)
      (show U f.R n+4 ≤ hiFactor f.R n by rw [(period_factors f.large n).2]; omega)
  have o : 0 ≤ (i.2:ℝ)*upper f.R n := by positivity
  simp only [patchTile,endAt,Ten.around] at r
  rw [← NNReal.coe_lt_coe,← NNReal.coe_le_coe,upper]
  push_cast
  constructor <;> linarith

def patch : Work f n x a where
  locations := (patchIndex f n).image (patchTile f n x a)
  count := patch_count f n x a
  inside := by
    intro p j
    obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp j
    obtain ⟨g,l⟩ := Finset.mem_product.mp k
    rintro ⟨y,t⟩ r
    obtain ⟨_,v,w⟩ := (Ten.region_iff ..).mp r
    exact ⟨spatial f n x a (i := i) (Finset.mem_range.mp g) (Ten.spanMargin.old v),
      temporal f n x a (i := i) (Finset.mem_range.mp l) w⟩

end
end Gacs.Paper.SelfOrg
