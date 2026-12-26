module

public import Gacs.Paper.Uniform.LivePlan
public import Gacs.Paper.Uniform.LiveAccess

/-! I → F. Exact target of the high utility and order writers.
The gate schedule has access to addresses and dates, never to
payload. For the decision there is no new hypothesis: the old
installed six-lane vote is already this switch's decision. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Twelve Frontier Template
open scoped Classical Template.Eval Control
noncomputable section

namespace Plan
variable (p : Plan) (x : Sample)

def cfg (s : Level) : Config := ⟨p.mode,p.setup,utility s.next⟩
def call := switchWith p.codec (p.cfg x.s) (input x)
def saved := Store.store x.s (p.call x).effect.mail
def active := (p.call x).effect.orders.emit x.bottom +
  (updateBranch x.s (looks (input x)).center.head).toNat

theorem small : p.saved x < 2^Store.size x.s := Store.fits _ _

private theorem count (g : Fin 3 → Bool) :
    elect g = Eval.count g := by
  unfold elect majority Eval.count Nine.vote
  cases g 0 <;> cases g 1 <;> cases g 2 <;> rfl

private theorem panel_vote (v : Votes) (q : Eval.Panel)
    (h : v.localBits = fun r l => q (r,l)) : decision v = Eval.decision q := by
  unfold decision Eval.decision
  simp only [h,count]
  rfl

theorem latch : (p.call x).effect.vote = Eval.commit Uniform.device Tips x := by
  change (if decide (Eval.age x + 1 = x.s.process) then
      decision (read .center x).scalar.votes else x.data.center.2.1.result) = _
  simp only [Eval.commit,Eval.lastAge,decide_eq_true_eq]
  rw [panel_vote (read .center x).scalar.votes (Eval.panel Uniform.device Tips .center x) rfl]
  congr 1

theorem applied : (p.call x).control = Control.put (Template.next x)
    (Eval.commit Uniform.device Tips x) := by
  change Control.put (Control.step x.s (ports (input x) Cell.raw)) (p.call x).effect.vote = _
  rw [old,p.latch]

theorem chosen : (p.call x.blur).control.kind = (Template.next x).kind := by
  rw [p.applied,Control.put_kind,next_blur]; rfl

end Plan
end
end Gacs.Paper.Uniform.Live.Access
