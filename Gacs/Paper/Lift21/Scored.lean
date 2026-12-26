module

public import Gacs.Paper.Lift21.Pursuit

/-! §21.11. Only the potential for the count of gains can depend on an earlier tagged visit. The time allowance retains the physical G-size, the same adaptive policy and four actual charged draws. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

variable (F : Fields u n) (w : Sample b)
def scoredStep (score : Sample b → ℕ → Visit → ℕ) {N : ℕ} {H : Set (Sample b)} (p : Schedule b n (zone b.plan n x) N H)
    (i : Fin N) (z z' : Visit) :=
  z'.date ≤ z.date + attempt u n F w z ∧
  score w i.val z ≤ score w (i.val+1) z' ∧
    (5 * score w i.val z ≤ 4 * score w (i.val+1) z' ∨ adverseAt n m u x p w i)

/-- What remains of 21.9–11 on paths where no upper body has
appeared. The tag is the proof invariant selecting the visits
being followed. It is not an extra field of the local rule.
Only the stopped requests may be used to pay for a failed advance. -/
structure ScoredPursuit (H : Set (Sample b))
    (p : Schedule b n (zone b.plan n x) (rounds b.plan n) H) where
  tag : Sample b → ℕ → Visit → Prop
  initial : ∀ v ∈ H, (∃ y, seed m u n x v y) →
    ∃ z, tag v 0 z ∧ z.date ≤ openAt b.plan n 0
  real : ∀ v ∈ H, ∀ i z, tag v i z → live u n F v z
  score : Sample b → ℕ → Visit → ℕ
  pos : ∀ v ∈ H, ∀ i z, tag v i z → 0 < score v i z
  cap : ∀ v ∈ H, ∀ i z, tag v i z → score v i z ≤ 10 * Q b.plan.R n
  forward : ∀ v ∈ H, ∀ (i : Fin (rounds b.plan n)) z,
    tag v i.val z → z.date + attempt u n F v z ≤ byFinish b.plan n →
    ∃ z', tag v (i.val+1) z' ∧ z.date ≤ z'.date ∧
      scoredStep m u n x F v score p i z z'

def ScoreSeries (d : Draws b (zone b.plan n x) (rounds b.plan n)) :=
  ∃ L : Fin (rounds b.plan n + 1) → ℕ, (∀ i, 0 < L i) ∧
    (∀ i : Fin (rounds b.plan n), L i.castSucc ≤ L i.succ) ∧ L (Fin.last _) ≤ 10*Q b.plan.R n ∧
    ∀ i, grows L i ∨ ∃ j, w ∈ faults m u n d i j

def ScoreGoal : Prop :=
  ∀ {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)
    (F : Fields u n) (w : Sample b) {H : Set (Sample b)}
    {p : Schedule b n (zone b.plan n x) (rounds b.plan n) H},
    ScoredPursuit m u n x F H p → LocalInput m u n x w → w ∈ H →
      ScoreSeries m u n x w p.draws

def PriceGoal : Prop :=
  ∀ {N : ℕ} (L : Fin (N+1) → ℕ) (f : Layout) (n : ℕ) (c : ℝ),
    1 < c → (∀ i, 0 < L i) → (∀ i : Fin N, L i.castSucc ≤ L i.succ) →
    L (Fin.last N) ≤ 10*Q f.R n → (gains L).card ≤ allowance f n c

end
end Gacs.Paper.Lift21

