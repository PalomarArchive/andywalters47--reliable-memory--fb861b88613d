module

public import Gacs.Adaptive.Reveals
public import Mathlib.Tactic.Ring

/-! Adapted tests for the first hit in Example 7.5. They may wait
through arbitrarily many letters, choose tests from past observations
and interleave. The ratio is a local hypothesis, checked separately
for every possible input triple. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong MeasureTheory
noncomputable section

variable {q N : ℕ} {P : Table q}

structure Test (q : ℕ) where
  ask : History q → Word q → Option Bool
  cost : History q → ℝ
  nonneg : ∀ h, 0 ≤ cost h

/-- A truth marker is a hit in the smaller set. Both truth values
are hits in the larger set. The absence of an answer means wait. -/
def yes : Option Bool → ℝ
  | some true => 1
  | _ => 0

def hit : Option Bool → ℝ
  | some _ => 1
  | none => 0

/-- Conditional mass comparison without division by the probability
of a hit. In particular impossible hits are allowed. -/
def Valid (P : Table q) (N : ℕ) (T : Test q) :=
  ∀ h : History q, h.length < N → ∀ r,
    (∑ b, P.entry r b * yes (T.ask h b)) ≤
      T.cost h * (∑ b, P.entry r b * hit (T.ask h b))

variable {T : Test q}

/-- Save the price at the time of the first answer, never after it. -/
def result (T : Test q) : History q → Option (Bool × ℝ)
  | [] => none
  | b :: h =>
    match result T h with
    | some x => some x
    | none => (T.ask h b).map (fun d => (d,T.cost h))

def winnings (T : Test q) : Capital q := fun h =>
  match result T h with
  | none => 1
  | some (true,c) => c⁻¹
  | some (false,_) => 0

def active (T : Test q) (h : History q) :=
  result T h = none ∧ ∃ b, T.ask h b ≠ none

/-- Whenever a first answer is recorded the saved cost is nonnegative. -/
theorem result_nonneg (T : Test q) (h : History q) {d : Bool} {c : ℝ}
    (e : result T h = some (d,c)) : 0 ≤ c := by
  induction h with
  | nil => contradiction
  | cons b h ih =>
    rw [result] at e
    cases r : result T h with
    | some x => rw [r] at e; exact ih (r.trans e)
    | none =>
      rw [r] at e
      cases a : T.ask h b with
      | none => simp [a] at e
      | some t =>
        simp [a] at e
        exact e.2 ▸ T.nonneg h

/-- A stopped test or one that cannot respond to this observation
does not change on any branch. -/
theorem quiet (T : Test q) : Uses N (winnings T) (active T) := by
  intro h _ no b
  have stable : result T (b::h) = result T h := by
    rw [result]
    cases r : result T h with
    | some => rfl
    | none =>
      have e : T.ask h b = none := by
        by_contra ne
        exact no ⟨r,b,ne⟩
      simp [e]
  simp only [winnings,stable]

/-- Before the first answer the return is the paid success divided by
its announced bound, or the initial unit while still waiting. -/
theorem payout (T : Test q) {h : History q} (noneYet : result T h = none) (b : Word q) :
    winnings T (b::h) =
      yes (T.ask h b) * (T.cost h)⁻¹ + (1 - hit (T.ask h b)) := by
  simp only [winnings,result,noneYet]
  cases e : T.ask h b with
  | none => simp [yes,hit]
  | some d => cases d <;> simp [yes,hit]

/-- A valid test has no positive expected gain. A recorded success
with zero price is valued at zero here. The zero-cost case is tracked
by a separate test below. -/
theorem normalized (valid : Valid P N T) : Fair P N (winnings T) := by
  constructor
  · intro h
    unfold winnings
    split
    · exact zero_le_one
    · exact inv_nonneg.mpr (result_nonneg _ _ (by assumption))
    · exact le_rfl
  intro h lt r
  by_cases e : result T h = none
  · have nonneg : 0 ≤ ∑ b, P.entry r b * hit (T.ask h b) := by
      apply Finset.sum_nonneg
      intro b _
      apply mul_nonneg (P.range r b).1
      cases T.ask h b <;> simp [hit]
    have pay : (∑ b, P.entry r b * yes (T.ask h b)) * (T.cost h)⁻¹ ≤
        ∑ b, P.entry r b * hit (T.ask h b) := by
      rcases (T.nonneg h).eq_or_lt with z | pos
      · simpa [← z] using nonneg
      · rw [← div_eq_mul_inv,div_le_iff₀ pos,mul_comm _ (T.cost h)]
        exact valid h lt r
    simp_rw [payout T e, mul_add, mul_sub, mul_one, ← mul_assoc,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,P.total]
    rw [show winnings T h = 1 by simp [winnings,e]]
    linarith
  · simp_rw [quiet (N := N) T h lt (fun a => e a.1), ← Finset.sum_mul,P.total,one_mul]
    exact le_rfl

/-- A separate reserve detects any success charged at zero. It starts
at zero. Such a success can therefore occur only on a null event. -/
def freeWin (T : Test q) : Capital q := fun h =>
  if result T h = some (true,0) then 1 else 0

/-- The exceptional zero-price success also has a fair certificate. -/
theorem free_fair (valid : Valid P N T) : Fair P N (freeWin T) := by
  constructor
  · intro h
    unfold freeWin
    split <;> simp
  intro h lt r
  cases w : result T h with
  | some x =>
    simp [freeWin,result,w,P.total]
  | none =>
    by_cases z : T.cost h = 0
    · have each (b : Word q) : freeWin T (b::h) = yes (T.ask h b) := by
        cases t : T.ask h b with
        | none => simp [freeWin,result,w,t,yes]
        | some d => cases d <;> simp [freeWin,result,w,t,z,yes]
      simp_rw [each]
      simpa [freeWin,w,z] using valid h lt r
    · have each (b : Word q) : freeWin T (b::h) = 0 := by
        cases t : T.ask h b <;> simp [freeWin,result,w,t,z]
      simp_rw [each]
      simp [freeWin,w]

end
end Gacs.Adaptive
