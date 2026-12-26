module

public import Gacs.Paper.Time19.SealGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

/-- The issue date is measured from the known query, before testing the prefix.
An early strike can leave a counterfeit countdown on the first nine dwells. -/
def settle (f : Layout) (n : ℕ) (a : Time) (i : ℕ) :=
  a + 62000000*(upper f.R n:Time) ≤ i

def waitTest (p : Design) (n : ℕ) (x : ℤ) (a : Time) (w : Sample p.base) (i : ℕ) :=
  settle p.plan n a i ∧ trigger p n x a w i

def waitFor (p : Design) (n : ℕ) (x : ℤ) (a : Time) : Sampling p :=
  ⟨area p.plan n x,stop n a (area p.plan n x) (waitTest p n x a)⟩

def patient : Choice := fun g _ => waitFor (installed g)
def PatientEntry := Dated patient ∧ Causal patient

def Trail (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) (lo hi : Time) :=
  (lo = seedAt j.s e.u ∧ ¬EarlyHit g e ∧ Period g e hi) ∨
  (lo = afterStorm e ∧ EarlyHit g e ∧ Restored e hi)

/-- At the paid lower date read a present address zero, agree with the actual pulse
and be the first such signal on the current restored or uninterrupted strip. -/
structure SignalAt (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) (lo : Time)
    (i : ℕ) : Prop where
  date : dated (installed g).plan j.n e.a (i+delay (installed g).plan j.n:ℕ)
  paid : e.u+9*j.s.high ≤ (i+delay (installed g).plan j.n:ℕ)
  lower : lo ≤ i
  present : ∀ l : ℕ, lo ≤ l → l ≤ i → j.L.L.present (j.h e.x l)
  on : gate (installed g) j.n e.x j.w i
  first : ∀ l : ℕ, lo ≤ l → l < i → ¬gate (installed g) j.n e.x j.w l

def PatientChoice : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) lo hi i, j.startBirth →
    Occupied g e → Trail g e lo hi → SignalAt g e lo i →
    (patient g j.trial j.n e.x e.a).when j.w = (i+delay (installed g).plan j.n:ℕ)

end
end Gacs.Paper.Frontier.Time19
