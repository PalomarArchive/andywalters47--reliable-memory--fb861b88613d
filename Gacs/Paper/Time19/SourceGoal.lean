module

public import Gacs.Paper.Time19.Sensor

/-! §§19.7 and 20.2(5). A physical pin before the probability
argument. The only history used by the precursor at the first cell
is the actual lower letter. No prior knowledge of the later switch
or of surviving damage is available to the sensor. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

def gate (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (j : ℕ) :=
  let h := (p.cell n (p.history n w x j)).2
  h.kind = .member ∧ h.core.val.addr.val = 0 ∧
  h.core.val.age.val = pulse (p.lev n) ∧ h.marchWait.val = 132

structure Precursor (p : Design) (n : ℕ) (x : ℤ) (a u : Time) (w : Sample p.base)
    (j : ℕ) : Prop where
  date : dated p.plan n a (j + delay p.plan n : ℕ)
  paid : u + 9 * (upper p.plan.R n:Time) ≤ (j + delay p.plan n : ℕ)
  present : ∀ l : ℕ, u ≤ l → l ≤ j → (p.floor n).L.present (p.history n w x l)
  on : gate p n x w j
  first : ∀ l : ℕ, u ≤ l → l < j → ¬gate p n x w l

def Protected : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a, let p := installed g
    ∀ w ∈ crop p.qread m n x a, protectedReads (p.reader n) (p.history n w)

def Source : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a, let p := installed g
    ∀ w ∈ crop p.qread m n x a, ∀ u v, SelfOrg.guarded p.orbit m (n+1) x a w u v →
      ∃ j, Precursor p n x a u w j ∧ InstalledAt g m n x w v (j + delay p.plan n)

def FromSource : Prop := Protected → Source → Draw sampler

end
end Gacs.Paper.Frontier.Time19
