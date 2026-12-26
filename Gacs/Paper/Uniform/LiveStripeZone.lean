module

public import Gacs.Paper.Uniform.LiveStripeFault

/-! §19.3. Coordinates of the data and opposite-half Pl-redun
bits. There are P field positions per cell and two redundancy
positions, all carrying the same base bit index in parallel. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}


variable {p i j k : ℕ}

/-- Within a short group the omitted stripe is i/8. -/
def rank (p i j : ℕ) := if i < 8*p ∧ i < 8*j then j-1 else j

theorem rank_bound (b : j < p) (e : ¬(8*j ≤ i ∧ i < 8*j+8)) :
    54 * rank p i j + 54 ≤ pitch p i := by
  unfold rank pitch
  split_ifs <;> omega

def data (p i j k : ℕ) := first p i + 54 * rank p i j + k/p
def check (p i k : ℕ) := first p i + k/2

theorem data_place (b : j < p) (e : ¬(8*j ≤ i ∧ i < 8*j+8)) (u : k < 54*p) :
    first p i ≤ data p i j k ∧ data p i j k < first p (i+1) := by
  have l := rank_bound b e
  have r := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr u
  rw [step (by omega : 0 < p)]
  unfold data
  generalize k/p = y at r ⊢
  omega

theorem check_place (b : 2 ≤ p) (i : ℕ) (u : k < 54*p) :
    first p i ≤ check p i k ∧ check p i k < first p (i+1) := by
  have h := redun b i
  rw [step (by omega : 0 < p)]
  unfold check
  omega

def half (H : ℕ) (right : Bool) (k : ℕ) := if right then 2*H-1-k else k

variable {H : ℕ}
theorem within (l : first p i ≤ k) (r : k < first p (i+1))
    (fit : first p (i+1) ≤ H) (side : Bool) :
    touches p H i (half H side k) := by
  unfold half touches fold
  split <;> omega

/-- The physical pitch, both ends and both bands are explicit.
A true stripe reads data on its own side, checks on the other. -/
inductive Band where
  | field (lane : ℕ)
  | redun (high : Bool)

def contact (p H i j k : ℕ) (side : Bool) : ℕ × Band :=
  if 8*j ≤ i ∧ i < 8*j+8 then
    (half H (!side) (check p i k), .redun (decide (k%2=1)))
  else (half H side (data p i j k), .field (k%p))

theorem touches_contact (a : 2 ≤ p) (b : j < p) (u : k < 54*p)
    (fit : first p (i+1) ≤ H) (side : Bool) :
    touches p H i (contact p H i j k side).1 := by
  unfold contact
  split
  · have h := check_place a i u
    exact within h.1 h.2 fit _
  rename_i g
  have h := data_place b g u
  exact within h.1 h.2 fit _


end
end Gacs.Paper.RS.Stripes

