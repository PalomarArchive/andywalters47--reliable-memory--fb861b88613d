module

public import Gacs.Paper.S05.BinaryField

/-! Gács Example 5.15 with the concrete binary symbols
of p. 49. Counts refer to whole symbols. -/

@[expose] public section

namespace Gacs.Paper.RS
open Gacs.Strong (Word)
noncomputable section

variable {A B : Type} {n r N t : ℕ}

def relabel (e : A ≃ B) (φ : BlockCode A (Block A n) N) :
    BlockCode B (Block B n) N where
  encode s := e ∘ φ.encode (e.symm ∘ s)
  decode y := e ∘ φ.decode (e.symm ∘ y)
  inverse := by
    intro s
    simp only [Equiv.symm_comp_self,Function.id_comp,
      φ.inverse _,← Function.comp_assoc,Equiv.self_comp_symm]

/-- A bijective relabeling preserves the number of
arbitrary symbol errors corrected. -/
theorem relabel_corrects [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    {φ : BlockCode A (Block A n) N} (ok : corrects φ t) :
    corrects (relabel e φ) t := by
  intro s y h
  have same : differences (e.symm ∘ y) (φ.encode (e.symm ∘ s)) =
      differences y ((relabel e φ).encode s) := by
    ext i
    rw [differs_iff,differs_iff]
    exact not_congr e.symm_apply_eq
  have near : apart t (e.symm ∘ y) (φ.encode (e.symm ∘ s)) := by
    rwa [apart,same]
  change e ∘ φ.decode (e.symm ∘ y) = _
  rw [ok _ _ near]
  exact funext fun _ => e.apply_symm_apply _

def binaryCode (s : ℕ) (room : n + 2*t + 1 ≤ 2 ^ width s) :
    BlockCode (Word (width s)) (Block (Word (width s)) n) (n + 2*t) := by
  classical
  exact relabel (bits s) (code (binaryPoints s room))

/-- A concrete binary code with n information symbols,
2t check symbols and the exact field width 2·3^s in
Example 5.15 corrects up to t damaged symbols. -/
theorem binary_corrects (s : ℕ) (room : n + 2*t + 1 ≤ 2 ^ width s) :
    corrects (binaryCode s room) t := by
  classical
  exact relabel_corrects (bits s) (code_corrects (binaryPoints s room))

/-- The first n binary symbols coincide exactly with the
input, including their bit order. -/
theorem binary_systematic (s : ℕ) (room : n + 2*t + 1 ≤ 2 ^ width s)
    (u : Block (Word (width s)) n) :
    takeInfo t ((binaryCode s room).encode u) = u := by
  funext i
  change bits s ((transmit (binaryPoints s room) ((bits s).symm ∘ u)) (Fin.castAdd (2*t) i)) = _
  rw [transmit,Fin.append_left,Function.comp_apply,Equiv.apply_symm_apply]

end
end Gacs.Paper.RS
