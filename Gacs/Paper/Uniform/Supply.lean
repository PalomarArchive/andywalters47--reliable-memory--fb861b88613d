module

public import Gacs.Paper.Uniform.Program
public import Gacs.Paper.Frontier.Processor

/-! I → F. Supply the two evaluator obligations on the very
same upper load and parameter width as Frontier.Design. The
three meaning checks on the instructions and the physical
space and period bounds are separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Frontier
noncomputable section

def allocation (P : Rules) (H : Params) (W q : ℕ) : Design.Allocation :=
  ⟨extent P H q,1,charge P H W q⟩

theorem positive (s : Twelve.Level) (u : Upper.Sizes) : 0 < Upper.total s u := by
  unfold Upper.total Bus.count Bus.tail Bus.portBits; omega

theorem supplied (d : Design) (n W : ℕ) (P : Rules) (H : Params)
    (fixed : d.program = program P W)
    (raw : d.args n = params (Upper.total (d.lev n) (d.slots n)) H)
    (width : narrow P H W (Upper.total (d.lev n) (d.slots n)))
    (shape : wellFormed P (d.args n) (Upper.total (d.lev n) (d.slots n))) :
    let c := allocation P H W (Upper.total (d.lev n) (d.slots n))
    d.interpreter n c ∧ d.runtime n c := by
  intro c
  rw [raw] at shape
  unfold Design.interpreter Design.runtime
  rw [fixed,raw]
  exact ⟨uniform P H W _ (positive _ _) width shape,le_rfl⟩

end
end Gacs.Paper.Uniform
