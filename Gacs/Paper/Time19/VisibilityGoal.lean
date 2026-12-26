module

public import Gacs.Paper.Time19.Sensor

/-! §10.3 → §19.5 → §20.2. The iterated damage charge can look
ahead. A full n-history value at t is determined at t+6H_n. The
unmarked observation used by Randomize only needs t+6H_{n-1}, and
at the bottom it needs no delay. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

def band (f : Layout) (n : ℕ) (x : ℤ) :=
  Finset.Icc (x-12*(B f.R n:ℤ)) (x+12*(B f.R n:ℤ))

def Exact : Prop :=
  ∀ {b : Bottom} (q : Scheme b) (n : ℕ) (x : ℤ) (t h : Time) (w v : Sample b),
    t + 6 * (upper b.plan.R n:Time) ≤ h →
    Lift21.agrees (band b.plan n x) h w v →
    hist (scheme q) n w x t = hist (scheme q) n v x t

def Visibility : Prop :=
  ∀ {b : Bottom} (q : Scheme b) (n : ℕ) (x : ℤ) (t h : Time) (w v : Sample b),
    t + (delay b.plan n:Time) ≤ h →
    Lift21.agrees (band b.plan n x) h w v →
    watch q n w x t = watch q n v x t

end
end Gacs.Paper.Frontier.Time19
