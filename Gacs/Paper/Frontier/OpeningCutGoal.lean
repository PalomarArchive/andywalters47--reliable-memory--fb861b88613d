module

public import Gacs.Paper.Frontier.Ignition

/-! §§21.7, 21.12. The clean strip already comes with a short
exception to the initial colour condition. Select that interval,
extend it to the maximum allowed width, and show that any
witnessed trace still works. This does not posit the trace. -/

@[expose] public section

namespace Gacs.Paper.Frontier.OpeningCut
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Lift21
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {δ : ℝ} (r : Rise p δ)

def proper (z : Cut) :=
  z.hi-z.lo ≤ 7*Lift21.span p.plan r.n ∧ ∀ y,
    Lift21.goodStart r.m (u:=p.orbit) (w:=r.w) (n:=r.n) (x:=r.x)
      (lo:=z.lo) (hi:=z.hi) y

def origin (z : Cut) (k : ℕ) (v : ℤ) (t : Time) (d : Paint) :=
  Lift21.Trace p.orbit r.w r.n r.x z.lo z.hi k v t d

def CutGoal : Prop :=
  ∀ g (r : Rise (Assembly.receiver.design g) g.val),
    ∃ cut, proper r cut ∧
      ∀ z, proper r z → ∀ k v t d, origin r z k v t d → origin r cut k v t d

end
end Gacs.Paper.Frontier.OpeningCut
