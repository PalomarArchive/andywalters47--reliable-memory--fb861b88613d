module

public import Gacs.Paper.Frontier.ProbePorts

/-! §19.12. Looking at identical visible ports cannot change the data words
or adjacency seen by any command. The output, sample dates, service windows
and history are left fixed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Probe
open Eleven SelfOrg Twelve Nineteen Twenty
open scoped Classical
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} (z : Probe j)
    {y : Ten.Input j.U.S}
    (vis : Fourteen.ports j.U.L (z.f.view z.out.input) = Fourteen.ports j.U.L (z.f.view y))
include vis

theorem sameHeard (boot : z.heard) : (z.replaceInput y).heard := by
  obtain ⟨x,hx,e,h⟩ := boot
  exact ⟨x,hx,e.trans vis,h⟩

theorem sameAction (op : z.action) : (z.replaceInput y).action := by
  let read := Twenty.bulk j.U.L z.f.project
  have eq : read (z.f.view z.out.input) = read (z.f.view y) :=
    (Twenty.bulk_ports j.U.L z.f.project (z.f.view z.out.input)).symm.trans
    ((congrArg read vis).trans (Twenty.bulk_ports j.U.L z.f.project (z.f.view y)))
  exact op.trans (congrArg (Twenty.execute (z.f.command z.result)) eq)

end
end Gacs.Paper.Frontier.Probe
