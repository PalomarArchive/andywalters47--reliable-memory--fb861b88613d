module

public import Gacs.Paper.S10.Rule

/-! Definitions 10.14–10.15, p.103. Use the equations rather
than the smaller schematic picture in Figure 9. False denotes
I₀/W₀ and true denotes I₁/W₁. Keep time zero in the cleanliness
test whenever it belongs to the nominal window. The support
for spending on random updates is its positive-time part. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Rectangle region)

def pad (B : ℕ) (j : Bool) : ℤ := if j then 3*B else 0

def lo (B : ℕ) (x : ℤ) (j : Bool) := x - pad B j - (B:ℤ)/10
def hi (B : ℕ) (x : ℤ) (j : Bool) := x + B + pad B j + ((B:ℤ)+9)/10

def I (B : ℕ) (x : ℤ) (j : Bool) := Set.Ico (lo B x j) (hi B x j)
def active (T a u : Time) := a < u+2*T ∧ u ≤ a+3*T

def W (B : ℕ) (T : Time) (x : ℤ) (a : Time) (j : Bool) : Rectangle :=
  ⟨lo B x j,hi B x j,a-2*T,a+3*T⟩

def affects {S D : Type} (L : Alphabet S D) (B : ℕ) (h : History ℤ S)
    (x : ℤ) (u : Time) (j : Bool) :=
  ∃ y ∈ I B x j, h y u ∈ L.bad

def clear {S D : Type} (L : Alphabet S D) (B : ℕ) (T : Time) (h : History ℤ S)
    (x : ℤ) (a : Time) (j : Bool) :=
  ∀ u, active T a u → ¬affects L B h x u j

variable {B : ℕ} {x y : ℤ} {T a u : Time} {j : Bool}

/-- The integer sites are exactly those in Gács's fractional
intervals, with the endpoints cleared of denominators. The wide one has
one body more on each side, so that it holds both arms of any visible neighbor. -/
theorem in_I : y ∈ I B x j ↔
    10*x-(if j then 31 else 1)*B ≤ 10*y ∧ 10*y < 10*x+(if j then 41 else 11)*B := by
  cases j <;> simp only [I,lo,hi,pad,Set.mem_Ico,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- W₀ and W₁ cover the positive portion of the original
interval, including the right endpoint. -/
theorem in_W : (y,u) ∈ region (W B T x a j) ↔ y ∈ I B x j ∧ 0 < u ∧ active T a u := by
  change _ ∧ a-2*T < u ∧ u ≤ a+3*T ↔ _ ∧ 0 < u ∧ a < u+2*T ∧ u ≤ a+3*T
  have e : a-2*T < u ↔ 0 < u ∧ a < u+2*T := by
    by_cases h : 2*T ≤ a
    · exact ⟨fun l => ⟨zero_le.trans_lt l,(tsub_lt_iff_left h).mp l |>.trans_eq (add_comm _ _)⟩,
        fun l => (tsub_lt_iff_left h).mpr (l.2.trans_eq (add_comm _ _))⟩
    · rw [tsub_eq_zero_of_le (le_of_not_ge h)]
      exact ⟨fun l => ⟨l,(lt_of_not_ge h).trans_le le_add_self⟩,And.left⟩
  rw [e,and_assoc]
  rfl

/-- The central site lies in both windows. -/
theorem center_in (b : 0 < B) (x : ℤ) (j : Bool) : x ∈ I B x j := by
  rw [in_I]
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Direct effects are included among effects via neighbors. -/
theorem smaller (B : ℕ) (x : ℤ) : I B x false ⊆ I B x true := by
  intro y k
  rw [in_I] at k ⊢
  simp only [Bool.false_eq_true,ite_false,ite_true] at k ⊢
  omega

/-- Every site between a cell and its possible neighbor,
including that neighbor, belongs to I₁. -/
theorem reach {z : ℤ} (n : nearSide B x j y)
    (k : z = y ∨ straddles x y z) : z ∈ I B x true := by
  rw [in_I]
  simp only [ite_true]
  cases j <;> simp only [nearSide,Bool.false_eq_true,ite_false,ite_true,straddles] at n k <;> omega

/-- A clear rectangle contains no bad state at any of its
sites, including the time origin when covered. -/
theorem clear.good {S D : Type} {L : Alphabet S D} {h : History ℤ S}
    (f : clear L B T h x a j) (p : y ∈ I B x j) (d : active T a u) : h y u ∉ L.bad :=
  fun e => f _ d ⟨_,p,e⟩

end
end Gacs.Paper.Ten
