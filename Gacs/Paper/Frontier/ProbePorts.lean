module

public import Gacs.Paper.Frontier.InstalledCore

/-! §§10, 19–20. A reset has to agree with the physical strip exactly.
Its input may replace hidden neighbours only if the corresponding
visible ports agree. The installed program must erase those differences. -/

@[expose] public section

namespace Gacs.Paper
open Frontier Eleven SelfOrg Twelve Nineteen Twenty
open scoped Classical
noncomputable section

namespace Frontier.Probe
variable {p : Design} {d : ℝ} {j : Stage p d} (z : Probe j)

def replaceInput (x : Ten.Input j.U.S) : Probe j :=
  {z with out := {z.out with input := x}}

def heard :=
  ∃ x, Ten.clean j.U.L x ∧ Fourteen.ports j.U.L (z.f.view x) = Fourteen.ports j.U.L (z.f.view z.out.input) ∧
    (z.replaceInput x).starts

theorem heard_of_starts (clean : Ten.clean j.U.L z.out.input)
    (boot : z.starts) : z.heard :=
  ⟨z.out.input,clean,rfl,boot⟩

/-- Every physical input used here is a clean symbol triple. No equality of
    answers is assumed in the reset condition. -/
def insensitive {s : Level} {u : Layer} (r : Source) (f : Frame s u) :=
  ∀ x y, Ten.clean u.L x → Ten.clean u.L y →
    Fourteen.ports u.L (f.view x) = Fourteen.ports u.L (f.view y) →
    Nine.runRules r.rules f.params (argument f x) =
      Nine.runRules r.rules f.params (argument f y)

theorem heardBit (cfg : compiled p.program z.f) (inv : insensitive p.program z.f)
    (clean : Ten.clean j.U.L z.out.input) (boot : z.heard)
    (run : z.ticks) (pay : z.service) (i : Fin z.f.n) :
    evolve (Nine.computer p.program.machine).Tr
      (Nine.reset _ z.f.space (Nine.inputText p.program.interpr p.program.rules z.f.params
        (argument z.f z.out.input)) (z.sample 0))
      z.f.time (z.f.pos+i.val:ℤ) 1 = Nine.binaryLetter (z.result i) := by
  obtain ⟨x,hx,vis,b⟩ := boot
  have same := inv _ _ hx clean vis
  have a (y : Ten.Input j.U.S) := Nine.interpret_strip
    ((Nine.computes_commutative ..).mpr cfg.1) (argument z.f y)
    z.f.time cfg.2 (z.sample 0) i
  rw [a,same.symm,← a]
  exact (z.replaceInput x).bit cfg b run pay i

def report (inv : insensitive p.program z.f) (cfg : compiled p.program z.f)
    (center : z.out.input.center = fromRow j.r j.h z.task.x z.task.u)
    (clean : Ten.clean j.U.L z.out.input)
    (boot : z.heard) (run : z.ticks) (pay : z.service)
    (effect : z.action)
    (finish : Twenty.finish j.r j.h z.task.x z.task.a z.task.v z.out.output) :
    Twenty.Work p.program z.f j.r j.h z.task.x z.task.a z.task.u z.task.v :=
  ⟨z.out.input,center,clean,z.out.output,
    ⟨z.sample 0,z.result,z.heardBit cfg inv clean boot run pay,effect⟩,finish⟩

end Frontier.Probe

def controlFrame (c : Design.Allocation) (s : Level) (z : Upper.Sizes)
    (a : Nine.Params) (r : Source) (w : c.space+1 ≤ s.Q) (b : 3*c.time ≤ s.compute) :
    Frame s (Upper.layer r.rules a s z) :=
  ⟨Upper.total s z,z.packet,a,Upper.load s z,Upper.tone,Upper.project s z,Upper.separate s z,
    (z.bus s).command,c.space,c.pos,c.time,w,b⟩

private theorem maskedCore (c : Design.Allocation) (s : Level) (z : Upper.Sizes)
    (a : Nine.Params) (r : Source) (w : c.space+1 ≤ s.Q) (b : 3*c.time ≤ s.compute)
    (mask : Upper.invisible s z r.rules a) :
    Probe.insensitive r (controlFrame c s z a r w b) := by
  intro x y hx hy same
  have h : Upper.sensed s z (Upper.tone x) = Upper.sensed s z (Upper.tone y) := same
  have eq := (mask _ (Upper.tone_clean hx)).symm.trans
    ((congrArg (Upper.command s z r.rules a) h).trans (mask _ (Upper.tone_clean hy)))
  unfold Upper.command Upper.triple at eq
  unfold argument controlFrame
  exact eq

private theorem maskedAt (p : Design) (n : ℕ) (c : Design.Allocation)
    (w : c.space+1 ≤ (p.lev n).Q) (b : 3*c.time ≤ (p.lev n).compute)
    (mask : Upper.invisible (p.lev n) (p.slots n) p.program.rules (p.args n)) :
    Probe.insensitive p.program (p.frame n c w b) :=
  maskedCore c (p.lev n) (p.slots n) (p.args n) p.program w b mask

namespace Installation
variable (owner : Installation) (g : Goal) (n : ℕ)

set_option maxRecDepth 3400 in
set_option maxHeartbeats 900000 in
/-- This is true of the installed program at every level, regardless of payload. -/
theorem blind : Probe.insensitive (owner.design g).program (owner.frame g n) := by
  let p := owner.design g
  have mask : Upper.invisible (p.lev n) (p.slots n) p.program.rules (p.args n) := by
    unfold p
    rw [owner.fixed g, Design.directory]
    exact (Uniform.Live.Desk.machine (owner.instructions g)).invisible Uniform.Template.calls _ _
  unfold frame Uniform.Fabric.staged
  apply maskedAt
  exact mask

end Installation

end
end Gacs.Paper
