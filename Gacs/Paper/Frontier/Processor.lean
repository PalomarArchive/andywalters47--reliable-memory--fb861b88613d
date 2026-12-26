module

public import Gacs.Paper.Frontier.Circuit
public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.Uniform.Progress

/-! I and J → F. The actual terminal work-track bit is read from the history after reset, guarded switches and local service. The explicit instruction interpreter checks the full upper deterministic record. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Design
variable (p : Design) (n : ℕ) (c : Allocation)

def interpreter :=
  Nine.computes p.program.machine p.program.interpr p.program.rules (p.args n)
    (Upper.total (p.lev n) (p.slots n)) p.program.cost c.space c.pos

def runtime :=
  Nine.workTime p.program.cost (Nine.text p.program.rules (p.args n)).length
    (Upper.total (p.lev n) (p.slots n)) ≤ c.time

def checkedFrame (s : Level) (z : Upper.Sizes) (a : Nine.Params) (r : Source)
    (w : c.space+1 ≤ s.Q) (b : 3*c.time ≤ s.compute) :
    Frame s (Upper.layer r.rules a s z) :=
  ⟨Upper.total s z,z.packet,a,Upper.load s z,Upper.tone,Upper.project s z,Upper.separate s z,
    (z.bus s).command,c.space,c.pos,c.time,w,b⟩

set_option maxHeartbeats 1100000 in
private theorem checkProgram (s : Level) (z : Upper.Sizes) (a : Nine.Params) (r : Source)
    (w : c.space+1 ≤ s.Q) (b : 3*c.time ≤ s.compute)
    (i : Nine.computes r.machine r.interpr r.rules a (Upper.total s z) r.cost c.space c.pos)
    (t : Nine.workTime r.cost (Nine.text r.rules a).length (Upper.total s z) ≤ c.time)
    (m : Upper.invisible s z r.rules a) (e : Upper.emit s z r.rules a)
    (f : Upper.erase s z r.rules a) :
    compiled r (checkedFrame c s z a r w b) ∧ instruction r (checkedFrame c s z a r w b) :=
  ⟨⟨i,t⟩,fun k hk => Upper.correct s z r.rules a m e f (Upper.tone k) (Upper.tone_clean hk)⟩

set_option maxHeartbeats 1100000 in
/-- The two evaluator obligations and three ordinary header
checks imply the complete uniformity assertion at this level. -/
theorem programAt (w : c.space+1 ≤ (p.lev n).Q) (b : 3*c.time ≤ (p.lev n).compute)
    (i : p.interpreter n c) (t : p.runtime n c)
    (m : Upper.invisible (p.lev n) (p.slots n) p.program.rules (p.args n))
    (a : Upper.emit (p.lev n) (p.slots n) p.program.rules (p.args n))
    (e : Upper.erase (p.lev n) (p.slots n) p.program.rules (p.args n)) :
    compiled p.program (p.frame n c w b) ∧
      instruction p.program (p.frame n c w b) :=
  checkProgram c (p.lev n) (p.slots n) (p.args n) p.program w b i t m a e

abbrev Tape := (p.floor n).S → Nine.Full p.program.machine.work
end Design

variable {p : Design} {d : ℝ} {j : Stage p d}

/-- One work episode at one colony. Only the input, output
and sampling dates are provided by the history extraction.
The actual strip values are read off that history. -/
structure Probe (j : Stage p d) where
  task : j.Task
  f : Frame j.s j.U
  tape : p.Tape j.n
  out : j.Output

namespace Probe
variable (z : Probe j)

def sample : Rows ℤ (Nine.Full p.program.machine.work) :=
  fun k x => z.tape (j.h (z.task.x+x*j.M.B)
    (min z.task.v (max z.task.u (z.out.date x k))))

def text := p.program.interpr ++ Nine.formInput p.program.rules z.f.params
  (argument z.f z.out.input)

def starts :=
  ∀ x, Uniform.closed z.f.space x → z.sample 0 x =
    Nine.setup (Nine.bigger p.program.machine.work) (Nine.letters z.text) z.f.space x

def ticks :=
  ∀ k x, Uniform.closed z.f.space x → z.sample (k+1) x = z.sample k x ∨
    z.sample (k+1) x = nextRow (Nine.marching p.program.machine) (z.sample k) x

def service :=
  Uniform.windows p.program.machine z.f.space z.sample z.f.time z.out.readAt

def result : Strong.Word z.f.n := fun i =>
  decide (z.sample z.out.readAt (z.f.pos+i.val:ℤ) 1 = Nine.binaryLetter true)

def action :=
  z.f.project (j.U.L.det z.out.output) = outgoing z.f z.out.input z.result

/-- The direct evidence of a binary result is a consequence of
the simulated guarded work strip. Arbitrary unmonitored sites
outside its reset walls are permitted. -/
theorem bit (cfg : compiled p.program z.f) (boot : z.starts) (run : z.ticks) (pay : z.service)
    (i : Fin z.f.n) :
    evolve (Nine.computer p.program.machine).Tr
      (Nine.reset _ z.f.space (Nine.inputText p.program.interpr p.program.rules z.f.params
        (argument z.f z.out.input)) (z.sample 0))
      z.f.time (z.f.pos+i.val:ℤ) 1 = Nine.binaryLetter (z.result i) := by
  have e := Uniform.read_strip p.program z.f z.out.input cfg z.sample z.out.readAt
    ⟨boot,run⟩ pay (z.sample 0) i
  have a := Nine.interpret_strip ((Nine.computes_commutative ..).mpr cfg.1)
    (argument z.f z.out.input) z.f.time cfg.2 (z.sample 0) i
  have r := e.symm.trans a
  rw [a,result,r]
  cases Nine.runRules p.program.rules z.f.params (argument z.f z.out.input) i <;> rfl

def work (cfg : compiled p.program z.f)
    (center : z.out.input.center = fromRow j.r j.h z.task.x z.task.u)
    (clean : Ten.clean j.U.L z.out.input)
    (boot : z.starts) (run : z.ticks) (pay : z.service)
    (effect : z.action)
    (finish : Twenty.finish j.r j.h z.task.x z.task.a z.task.v z.out.output) :
    Twenty.Work p.program z.f j.r j.h z.task.x z.task.a z.task.u z.task.v :=
  ⟨z.out.input,center,clean,z.out.output,
    ⟨z.sample 0,z.result,z.bit cfg boot run pay,effect⟩,finish⟩

end Probe

end
end Gacs.Paper.Frontier
