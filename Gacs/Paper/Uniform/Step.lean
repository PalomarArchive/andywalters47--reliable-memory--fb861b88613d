module

public import Gacs.Paper.Uniform.Assemble

/-! I → Upper.emit. A fixed old-triple expression for the complete
binary control record. Vacancy is canonicalized, including all
delays. A replacement decision is written only on occupied output. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open scoped Classical Control
noncomputable section

abbrev next (x : Sample) := Control.step x.s x.old

theorem next_kind (x : Sample) : (next x).kind = (edit x).kind :=
  Control.commit_kind x.seen (edit x)

def nextVacant : Gate 154 (fun x => (next x).kind = .vac) :=
  inactive.rewrite (by intro x; rw [next_kind])

theorem result_eq (v : Sample → Control.Decision) (x : Sample) :
    (if (edit x).kind = .vac then Control.blankData x.s else result v x) =
      Control.put (next x) (v x) := by
  have h : next x = Control.commit x.seen (edit x) := rfl
  rw [Control.put,next_kind,h]
  by_cases t : (edit x).kind = .vac
  · rw [ite_eq_left t,ite_eq_left t,Control.commit,ite_eq_left t]
  rw [ite_eq_right t,ite_eq_right t,Control.commit,ite_eq_right t]
  rfl

def step (r : Calls) (v : Sample → Control.Decision)
    (b : Block 180 (fun _ => Binary.result) v) :
    Block 214 (fun x => Binary.record x.s) (fun x => Control.put (next x) (v x)) :=
  (Block.ite (d := 212) (p := fun x => (edit x).kind = .vac)
    (A := fun x => Binary.record x.s)
    (a := fun x => Control.blankData x.s) (b := result v)
    inactive.widen emptyRecord.widen (assemble r v b)).rename
      (fun x => congrArg (numberOf (Binary.record x.s)) (result_eq v x))

end
end Gacs.Paper.Uniform.Template
