module

public import Gacs.Paper.Uniform.LiveProduct

/-! §19.3. A lane exchanges the positions of its eight checks
with eight data positions beginning at 8j. All lanes use the
same points and field. Physical indices are common across lanes,
including the two opposite payload halves. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}


/-- Swap two disjoint eight-place windows. The bounded input
uses the original addresses through n+7. -/
def logical (n b i : ℕ) :=
  if n ≤ i then 8*b + (i-n)
  else if 8*b ≤ i ∧ i < 8*b+8 then n + (i-8*b) else i

def switchAt (h : 8*b + 8 ≤ n) (i : Fin (n+8)) : Fin (n+8) :=
  ⟨logical n b i.val,by unfold logical; split_ifs <;> omega⟩

theorem involutive (h : 8*b + 8 ≤ n) : Function.Involutive (switchAt h) := by
  intro i
  apply Fin.ext
  change logical n b (logical n b i.val) = i.val
  unfold logical
  split_ifs <;> omega

def exchange (h : 8*b + 8 ≤ n) : Equiv.Perm (Fin (n+8)) :=
  ⟨switchAt h,switchAt h,involutive h,involutive h⟩

theorem check_at (h : 8*b + 8 ≤ n) (k : Fin 8) :
    (exchange h (Fin.natAdd n k)).val = 8*b + k.val := by
  change (switchAt h _).val = _
  simp [switchAt,logical]

theorem data_at (h : 8*b + 8 ≤ n) (k : Fin n) :
    (exchange h (Fin.castAdd 8 k)).val =
      if 8*b ≤ k.val ∧ k.val < 8*b+8 then n+(k.val-8*b) else k.val := by
  change (switchAt h _).val = _
  change logical n b k.val = _
  unfold logical
  split_ifs <;> omega

theorem missing (h : 8*b + 8 ≤ n) (i : Fin (n+8)) :
    n ≤ ((exchange h).symm i).val ↔ 8*b ≤ i.val ∧ i.val < 8*b+8 := by
  change n ≤ (switchAt h i).val ↔ _
  change n ≤ logical n b i.val ↔ _
  unfold logical
  split_ifs <;> omega


end
end Gacs.Paper.RS.Stripes


