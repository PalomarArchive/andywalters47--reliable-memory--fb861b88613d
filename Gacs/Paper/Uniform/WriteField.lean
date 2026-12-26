module

public import Gacs.Paper.Uniform.Input

/-! I → Upper.command. Compile one packed result to an
unconditional, bounded instruction. Exact pointwise effect
holds also when the output span is empty. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable {a b f : Sample → ℕ} {d : ℕ}
  (l : Place a) (r : Place b) (u : Num d f)

def writeField : Instruction := ⟨[],area l r,.lets u.term.code,[]⟩

theorem declaration (x : Sample) (h : d ≤ Reader.cells) :
    Declared x.q x.F (writeField l r u) := by
  refine ⟨?_,?_,area_good l r x,?_,trivial⟩
  · simp [writeField]
  · simp [writeField]
  exact ⟨u.term,rfl,u.small.trans h,u.names x⟩

theorem effect (P : Rules) (x : Sample) (w : Word x.q) :
    command P x.F (specialize x.F (writeField l r u)) x.triple w =
      put w (a x) (b x) (Nine.binary (f x) (b x-a x)) := by
  have h : enabled (specialize x.F (writeField l r u)) x.triple := by
    simp [enabled,specialize,writeField]
  rw [command,Nine.guard,ite_eq_left h]
  simp only [assign,rhs,Nine.width,span,specialize,writeField,located,Nine.index,calculate,
    Expr.computed,u.correct]

theorem put_test {n : ℕ} (w : Word n) (a b v : ℕ) (i : Fin n) :
    put w a b (Nine.binary v (b-a)) i =
      if a ≤ i.val ∧ i.val < b then v.testBit (i.val-a) else w i := by
  by_cases h : a ≤ i.val ∧ i.val < b
  · have k : i.val-a < (Nine.binary v (b-a)).length := by
      rw [Nine.binary,List.length_ofFn]; omega
    rw [put,ite_eq_left h,ite_eq_left h,List.getElem?_eq_getElem k,Option.getD_some]
    simp [Nine.binary]
  exact (outside_write w _ _ _ i h).trans (ite_eq_right h).symm

end
end Gacs.Paper.Uniform.Template
