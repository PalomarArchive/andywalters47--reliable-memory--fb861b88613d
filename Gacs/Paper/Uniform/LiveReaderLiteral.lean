module

public import Gacs.Paper.Uniform.LiveArm
public import Gacs.Paper.Frontier.LiftCall

/-! §§9.9, 11.6, 19.1, 19.5. One level-independent text for the candidate 305/128 plan. Every row, including the correction and fallback instructions, is generated from the old call and the fixed directory. The general installation theorem charges the full literal. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Receiver
open Twelve Template Access Parity
open scoped Classical
noncomputable section

variable {m : ℕ} {D : Sample → Need} (u : Demand m 144 D)

def ready : Live.Test m 150 (fun t => pending (D t)) :=
  let place := Live.Test.both (u.input.slot.lt (Form.const 30)) (u.output.slot.lt (Form.const 30))
  let read := Live.Test.both (Flag.yes u.read).widen place
  Live.Test.both (u.scope.eq (Form.const 0)).widen read

def circuit (setup : ℕ) : CircuitRows (plan setup) m D :=
  let fused := Parity.Syntax.branch ((u.scope.eq (Form.const 7)).widen (e:=200))
    (HomeBand.rows u).widen (RelayVote.ordinary u).widen
  ⟨(Parity.Syntax.broadRows u).widen,
    Parity.Syntax.branch ((ready u).widen (e:=202))
      (Script.dispatch u).widen fused.widen⟩

def literal (setup m : ℕ) : Literal (plan setup) m :=
  let h := Calendar.issued m (plan setup)
  Access.install _ (Protection.installArm m (plan setup) (fun d => circuit d setup)) h (circuit h.request.call setup)

end
end Gacs.Paper.Uniform.Live.Recover.Receiver

