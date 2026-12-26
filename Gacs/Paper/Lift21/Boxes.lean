module

public import Gacs.Paper.Lift21.Strips

/-! C → B. Bind F₁ and F₂ to the §10 restoration stack, actual §11 dimensions and incoming strip reserves, using the shifted (21.23). -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

set_option maxRecDepth 1400

variable (f : Layout) (n : ℕ) (a : ℤ)

def X := widthCount f n - 2*C₁
def endDate := start f (n+1) + 3 * upper f.R (n+1)
def Ysize := (C₂ + (Twelve.span₀+2+6) + 3) * hiFactor f.R n

/-- Allow the full 21.3 contact window plus six upper periods of
lookback and three of lookahead for the 10.16 tests.
The charge is already in the terminal size allowance. -/
theorem padded_size : Ysize f n ≤ allowanceSide f n := by
  refine le_trans ?_ (sizes f n).2.1
  unfold Ysize wide
  norm_num [C₂,Twelve.span₀,stay,girth]
  omega

def damage (b : Bottom) :=
  rectangle b n (roomL b.plan n a) (endDate b.plan n) (X b.plan n) (Ysize b.plan n)

/-- Exact extent of the middle rectangle, leaving one lower
probability interval as margin for restoration and old reserves. -/
theorem extent :
    roomL f n a + (X f n : ℤ) * B f.R n = roomR f n a := by
  have h : 2*C₁ ≤ widthCount f n := by
    have p := (base_factors f.large n).1
    have r := f.large
    unfold widthCount
    norm_num [C₁,C₂,Twelve.span₀]
    omega
  rw [X, Nat.cast_sub h]
  unfold roomL roomR widthCount span
  rw [show B f.R (n+1) = B f.R n * Q f.R n from rfl]
  push_cast
  ring

def boxTile (i : ℕ × ℕ) :=
  tile f n (roomL f n a) (endDate f n) i

/-- The tightened restoration supports, including their
temporal overhangs, are inside the outer strip. -/
theorem housed (i : ℕ × ℕ) (h : i.1 < X f n) :
    Seven.region (Ten.window (Eleven.size f.large n) (boxTile f n a i))
      ⊆ band f (n+1) a := by
  have l : 0 ≤ (i.1:ℤ)*B f.R n := by positivity
  have u : ((i.1:ℤ)+1) * B f.R n ≤ (X f n:ℤ) * B f.R n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i.1:ℤ)+1 ≤ (X f n:ℤ))
      (by positivity)
  rw [add_mul,one_mul] at u
  have e := extent f n a
  rintro ⟨x,t⟩ ⟨ins,_⟩
  have ⟨left,right⟩ := Ten.spanMargin.old (show Ten.spanMargin (B f.R n)
    (boxTile f n a i).1 x from ins)
  change roomL f n a + (i.1:ℤ)*B f.R n - 6*(B f.R n:ℤ) ≤ x at left
  change x < roomL f n a + (i.1:ℤ)*B f.R n + 7*(B f.R n:ℤ) at right
  change a - span f (n+1) ≤ x ∧ x < a + 2*span f (n+1)
  unfold roomL roomR at *
  have p : 6*(B f.R n:ℤ) ≤ span f n :=
    mul_le_mul_of_nonneg_right (by decide : (6:ℤ) ≤ (C₁:ℤ)) (by positivity)
  omega

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)

/-- A rectangle of individually paid tiles costs the count times
the single restoration price if all the actual supports fit. -/
theorem box_paid (V : Seven.Region) (l : ℤ) (t x y : ℕ)
    (room : ∀ i : ℕ × ℕ, i.1 < x → Seven.region (Ten.window
      (Eleven.size b.plan.large n) (tile b.plan n l t i)) ⊆ V) :
    paid m V (rectangle b n l t x y) ((↑(x*y:ℕ):ℝ) * error b.plan.R m.η n) := by
  let grid := Finset.range x ×ˢ Finset.range y
  let E (i : ℕ × ℕ) := Ten.hits (Eleven.size b.plan.large n)
    (scars b n) (tile b.plan n l t i)
  have h := m.restoration n
  have each (i : ℕ × ℕ) (k : i ∈ grid) : paid m V (E i) (error b.plan.R m.η n) := by
    simp only [grid,Finset.mem_product,Finset.mem_range] at k
    exact Seven.pointwise m.μ (Seven.monotone (h (tile b.plan n l t i))
      (room i k.1) (Set.Subset.refl _) le_rfl)
  apply reduce (count each) (Set.Subset.refl _)
  · apply Filter.Eventually.of_forall
    intro w d
    simp only [rectangle,Set.mem_iUnion,Set.mem_ofPred_eq,grid,E,exists_prop] at d ⊢
    exact d
  · simp [grid]

/-- Charge F₁ of (21.23) from the actual restoration stack.
The statement is local enough to multiply across separated strips. -/
theorem damage_paid :
    paid m (band b.plan (n+1) a) (damage n a b) (SelfOrg.loss b.plan m.η n) := by
  have v := sizes b.plan n
  refine reduce (box_paid n m _ (roomL b.plan n a) (endDate b.plan n)
    (X b.plan n) (Ysize b.plan n) (housed _ _ _)) (Set.Subset.refl _)
    (Filter.Eventually.of_forall (fun _ h => h)) ?_
  rw [SelfOrg.loss]
  apply mul_le_mul_of_nonneg_right _ (positive b.plan.large m.pos n).1.le
  exact funded_box b.plan n ((Nat.sub_le _ _).trans v.2.2.2.2.2.1) (padded_size b.plan n)

/-- Charge F₂ with the entire ordered-pair multiplicity from
the incoming reserves. Distinct separated lower starts have
disjoint supports even when their observation times coincide. -/
theorem pairs_paid (h : fundedAt m u n) :
    paid m (band b.plan (n+1) a) (pairEvent n a m u) (pairPrice c b.plan n) := by
  let E (z : ℤ × ℤ) := poor m u n z.1 ∩ poor m u n z.2
  have each (z) (l : z ∈ pairs b.plan n a) :
      paid m (band b.plan (n+1) a) (E z) (σ c b.plan n ^ 2) := by
    obtain ⟨k,d⟩ := Finset.mem_filter.mp l
    obtain ⟨i,j⟩ := Finset.mem_product.mp k
    exact pair (h _) (h _) (by unfold σ Adaptive.sigma; positivity) (separate _ _ _ _ d)
      (inside _ _ _ _ i) (inside _ _ _ _ j)
  refine reduce (count each) (Set.Subset.refl _)
    (Filter.Eventually.of_forall (fun _ e => e)) ?_
  rw [pairPrice,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast pair_count b.plan n a

end
end Gacs.Paper.Lift21
