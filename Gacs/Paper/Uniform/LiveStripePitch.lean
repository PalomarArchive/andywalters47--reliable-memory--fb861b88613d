module

public import Gacs.Paper.Uniform.LiveStripePlace

/-! §19.3. The two halves are reflected about their common
boundary. A short group holds P−1 data stripes, leaving a
check stripe for the other half on the two Pl-redun bands.
A full group holds P data stripes. Damage of width Δ=21 can
cross at most one label boundary, including at a pitch change. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}


variable {p i j k H : ℕ}

def first (p i : ℕ) := 54*(i*p - min i (8*p))
def pitch (p i : ℕ) := if i < 8*p then 54*(p-1) else 54*p
def fold (H k : ℕ) := min k (2*H-1-k)
def touches (p H i k : ℕ) :=
  k < 2*H ∧ first p i ≤ fold H k ∧ fold H k < first p (i+1)

theorem step (a : 0 < p) (i : ℕ) : first p (i+1) = first p i + pitch p i := by
  have h : i ≤ i*p := Nat.le_mul_of_pos_right _ a
  simp only [first,pitch,Nat.succ_mul]
  split <;> omega

theorem ample (a : 2 ≤ p) (i : ℕ) : 54 ≤ pitch p i := by
  unfold pitch
  split <;> omega

theorem monotone (a : 2 ≤ p) : Monotone (first p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step (by omega : 0 < p) i]
  omega

theorem total (p n : ℕ) (e : 8*p ≤ n) :
    first p (n+8) = n*(54*p) := by
  rw [first,min_eq_right (by omega : 8*p ≤ n+8),Nat.add_mul,Nat.add_sub_cancel]
  ring

theorem label_bound (a : 2 ≤ p) {l : ℕ}
    (x : touches p H i k) (y : touches p H j l)
    (e : k < l+21) (f : l < k+21) : j < i+2 := by
  by_contra! h
  have u : first p (i+2) ≤ first p j := monotone a h
  rw [step (by omega : 0 < p) (i+1)] at u
  have v := ample a (i+1)
  unfold touches fold at x y
  omega

theorem redun (a : 2 ≤ p) (i : ℕ) : 54*p ≤ 2*pitch p i := by
  unfold pitch
  split <;> omega


end
end Gacs.Paper.RS.Stripes

