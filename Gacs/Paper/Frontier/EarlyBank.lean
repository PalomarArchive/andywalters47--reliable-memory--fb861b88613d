module

public import Gacs.Paper.Frontier.EarlyRead

/-! §§19.5, 21.3. A sufficient condition on the sampled physical tape
at a first guarded capture. The eight digits must come from the rule. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start
open Eleven Twelve Thirteen Fourteen Nineteen Twenty Gacs.Paper.Uniform
open Strong (Word)
open Binary (bit depth timer both kind watch localData)
open Template.Eval (bears)
open scoped Classical
noncomputable section

variable {s : Level}


open Live Live.Access
variable {g : Goal} {K : ℕ} {p : Plan} {v : Literal p 128}
  (a : Assembly.Sized g K v) (j : Stage a.design g.val)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3400

def bank : Prop :=
  ∀ x t, j.startCapture x t →
    digits (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n) (block j.s j.L j.h x t)

theorem activation (h : bank a j) : j.activated := by
  intro x t hit
  exact acceptedRead (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
    (block j.s j.L j.h x t) hit.2.2.1.2.1 (h x t hit)

end
end Gacs.Paper.Frontier.Start
