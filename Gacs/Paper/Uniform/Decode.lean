module

public import Gacs.Paper.Uniform.Wire

/-! I → F, §19.8. Even malformed program outputs cannot ask the
packet decoder to replace the computed control by a payload bit.
The bridge uses exactly the scalar header and packet copies. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus

open Strong (Word)
noncomputable section

variable {s : Twelve.Level} (b : Bus s)

/-- Mail copies can never replace any bit of the computed
header, including the scalar utility. -/
theorem safe_command (x : Word b.count) :
    (b.command x).header = b.header (b.controlOf x) (b.utilityOf x) := by
  unfold command
  split <;> rfl

theorem control_execute (x : Word b.count) (v : Ten.Input (Twenty.Packets s b.packet)) :
    b.controlOf (Twenty.execute (b.command x) v).1 = b.controlOf x := by
  funext i
  simp only [controlOf,Twenty.execute,b.safe_command,header,fields,Fin.append_left]

private theorem clean_tail (x : Word b.count) (v : Ten.Input (Twenty.Packets s b.packet))
    (i : Fin b.tail) :
    (Twenty.execute (b.command x) v).1 (Fin.natAdd (b.control+b.utility) i) = false := by
  simp only [Twenty.execute,b.safe_command,header,fields,Fin.append_right]

/-- Packets and the resulting scalar utility field can be rejoined
after execution, with exactly the zero padding of the projection. -/
theorem execute_project (x : Word b.count) (v : Ten.Input (Twenty.Packets s b.packet))
    (d : Word b.control) (eq : b.controlOf x = d) :
    b.project d (b.join (b.utilityOf (Twenty.execute (b.command x) v).1)
      (Twenty.execute (b.command x) v).2) = Twenty.execute (b.command x) v := by
  subst d
  apply Prod.ext
  · funext i
    change Fin (b.control+b.utility+b.tail) at i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · exact congrFun (b.controlOf_proj _ _ |>.trans (b.control_execute x v).symm) k
      · rw [show (b.project _ _).1 (Fin.castAdd b.tail (Fin.natAdd b.control k)) =
             b.utilityOf (b.project _ _).1 k from rfl, b.utilityOf_proj]
        simp only [utilityOfAux,join,Fin.append_left,utilityOf]
    · simp only [project,header,fields,Fin.append_right,clean_tail]
  · funext i j
    simp only [project,packets,join,Fin.append_right,Equiv.symm_apply_apply]

/-- The vacancy command zeros all utility and packets. The
control still has to be supplied by the computed bits. -/
theorem clear_project (x : Word b.count) (v : Ten.Input (Twenty.Packets s b.packet))
    (d : Word b.control) (eq : b.controlOf x = d)
    (zero : b.utilityOf x = fun _ => false)
    (high : b.tag x true = false) (low : b.tag x false = true) :
    b.project d (fun _ => false) = Twenty.execute (b.command x) v := by
  subst d
  simp only [command,high,low,Bool.false_eq_true,ite_false,idle,zero]
  rfl

end
end Gacs.Paper.Uniform.Bus

