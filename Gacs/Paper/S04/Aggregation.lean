module

public import Gacs.Paper.S04.Example47

/-! Example 4.8, Definitions 4.9–4.10 and equation (4.1),
pp. 27–28. Concatenation uses block address as the outer
index, bit position as the inner index. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Field read)
noncomputable section

variable {Q q d r : ℕ}

def concat (w : Block (Word q) Q) : Word (Q*q) :=
  fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def splitWord (w : Word (Q*q)) : Block (Word q) Q :=
  fun i j => w (finProdFinEquiv (i,j))

/-- At the index of the jth bit of child i, concatenation
returns exactly that bit. -/
theorem concat_apply (w : Block (Word q) Q) (i : Fin Q) (j : Fin q) :
    concat w (finProdFinEquiv (i,j)) = w i j := by
  rw [concat,Equiv.symm_apply_apply]

/-- Splitting and then concatenating returns the same string. -/
theorem concat_split (w : Word (Q*q)) : concat (splitWord w) = w := by
  funext i
  simp only [concat,splitWord,Prod.mk.eta,Equiv.apply_symm_apply]

/-- Concatenating and then splitting loses no child word. -/
theorem split_concat (w : Block (Word q) Q) : splitWord (concat w) = w := by
  funext i j
  exact concat_apply w i j

def aggregation (Q q : ℕ) : BlockCode (Word q) (Word (Q*q)) Q :=
  ⟨splitWord,concat,concat_split⟩

variable (φ : BlockCode (Word q) (Word r) Q)
    (F : Field q d) (G : Field r (Q*d))

def aggregates :=
  ∀ w, read G (φ.decode w) = concat (fun i => read F (w i))

def controls (a : Fin Q) (γ : Word d → Word q) :=
  aggregates φ F G ∧ ∀ u, φ.encode u a = γ (read F (φ.encode u a))

variable {φ F G}

/-- The parent field of an encoded state consists precisely
of the designated track on all the children. -/
theorem aggregate_codeword (h : aggregates φ F G) (u : Word r) :
    read G u = concat (fun i => read F (φ.encode u i)) := by
  simpa only [φ.inverse u] using h (φ.encode u)

/-- Equation (4.1). Equal parent fields imply equal child
fields at every address. -/
theorem aggregate_eq (h : aggregates φ F G) {u v : Word r}
    (eq : read G u = read G v) (a : Fin Q) :
    read F (φ.encode u a) = read F (φ.encode v a) := by
  rw [aggregate_codeword h,aggregate_codeword h] at eq
  funext j
  simpa only [concat_apply] using congrFun eq (finProdFinEquiv (a,j))

/-- At a controlled address, agreement on the aggregated
parent field fixes the entire child state, including its
fields outside the aggregated track. -/
theorem control_eq {a : Fin Q} {γ : Word d → Word q}
    (h : controls φ F G a γ) {u v : Word r} (eq : read G u = read G v) :
    φ.encode u a = φ.encode v a :=
  (h.2 u).trans ((congrArg γ (aggregate_eq h.1 eq a)).trans (h.2 v).symm)

/-- The aggregation code from Example 4.8 aggregates the
whole lower word into the whole upper word. -/
theorem aggregates_all (hq : 0 < q) (hQ : 0 < Q) :
    aggregates (aggregation Q q) (all q hq) (all (Q*q) (Nat.mul_pos hQ hq)) :=
  fun _ => rfl

end
end Gacs.Paper
