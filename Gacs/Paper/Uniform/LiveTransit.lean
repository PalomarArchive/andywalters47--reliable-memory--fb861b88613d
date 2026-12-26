module

public import Gacs.Paper.Uniform.LiveRouteCost

/-! I → 19.5. Narrow Arg to the input tape, from the
three decoded arguments of p.187. Each bit travels to
the right by local copies from the old left neighbor.
The middle of its interval is the only capture date.
No wide bit enters the computation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Template
noncomputable section

/-- No new clock. Reuse the last two Q ages of the
preparation quarter, with one Q left after the transfers. -/
def begin (s : Level) := 2*Template.Eval.unit s-2*s.Q
def elapsed (x : Sample) := Template.Eval.tick x - begin x.s

theorem reserved (s : Level) (n : ℕ) (h : calendarFee n ≤ s.plan.R)
    (g : Geometry) (p : g.duration ≤ s.Q) (a : ℤ) :
    let w : Visit := ⟨s,a,n⟩
    Template.Eval.unit s + 6*w.legalPeriod + 5*w.code + 4*s.Q ≤ begin s ∧
    begin s + g.duration + s.Q ≤ 2*Template.Eval.unit s := by
  let w : Visit := ⟨s,a,n⟩
  have y : 6*w.legalPeriod + 5*w.code + 6*s.Q ≤ Template.Eval.unit s := (w.phase h).1
  intro v
  change Template.Eval.unit s + 6*w.legalPeriod + 5*w.code + _ ≤ _ ∧ _
  unfold begin
  omega

end
end Gacs.Paper.Uniform.Live.Desk
