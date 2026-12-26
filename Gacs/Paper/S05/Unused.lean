module

public import Gacs.Paper.S05.Proposition517

/-! Board #4004. Repeated Example 4.7, a counterexample
to Proposition 5.17 at the printed level of generality.
This hierarchy is not assumed to aggregate. -/

@[expose] public section

namespace Gacs.Paper.Example47
noncomputable section

def fixedFill : Letter := fun j => decide (j.val = 5)
def repeatCode : Hierarchy (Letters (fun _ => 12)) where
  Q _ := 31
  interior _ := by decide
  φ _ := code fixedFill

/-- This example really is a configuration code under
sliding decoding at each level, including on shifted
inputs and configurations with gaps. -/
theorem repeat_inverse : configurationCodes repeatCode (fun _ => vacancy) := by
  intro k a sep _
  exact configuration_inverse (fill := fixedFill)
    (encode_emits _ _ (size_pos repeatCode k) sep) (encode_fill _ _ _ _ _) sep

/-- Fixing the first unused bit to one ensures no emitted
child is ever the blank symbol. -/
theorem repeat_occupied : preservesCells repeatCode (fun _ => vacancy) := by
  intro k u _ i eq
  change encode fixedFill u i = blank at eq
  have h := congrFun eq 5
  change true = false at h
  contradiction

def keep : Fin (12-6) ↪ Fin 12 where
  toFun j := if j.val = 5 then 11 else ⟨j.val,by omega⟩
  inj' := by
    unfold Function.Injective
    decide

/-- Keeping only the address and final bit of each child
suffices for exact recovery of every upper word. -/
theorem middle_six (k : ℕ) : expendable (repeatCode.φ k) 6 := by
  change expendable (code fixedFill) 6
  refine ⟨by decide,keep,?_⟩
  intro u v eq
  funext i
  have final := congrFun (congrFun eq (⟨i.val,by omega⟩ : Fin 31)) 5
  exact (stored fixedFill u i).symm.trans (final.trans (stored fixedFill v i))

/-- With this hierarchy every dispensable fraction equals
one half. The series does not even converge, so it cannot
have a sum less than one. -/
theorem nonsummable :
    ¬Summable (relative (fun _ => 12) (fun _ => 6)) := by
  change ¬Summable (fun _ : ℕ => ((6:ℕ):ℝ) / (12:ℕ))
  rw [summable_const_iff]
  norm_num

end
end Gacs.Paper.Example47
