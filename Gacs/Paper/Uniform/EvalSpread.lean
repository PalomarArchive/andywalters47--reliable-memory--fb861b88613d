module

public import Gacs.Paper.Uniform.EvalCommit

/-! I → F, (19.4) and 19.6. The actual one-dimensional fan-out
from a stable source costs at most Q windows each serving
every position once. Windows need not have equal lengths.
No value is assumed for the initial lane or outside the colony. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Twelve
noncomputable section

def member (Q : ℕ) (p : ℤ) := 0 ≤ p ∧ p < Q
def inward (k p : ℤ) := if p < k then p+1 else p-1

structure Sweep (Q T : ℕ) (k : ℤ) (goal : Bool) (v : ℕ → ℤ → Bool) where
  puts : ℕ → ℤ → Prop
  dates : ℕ → ℕ
  order : Monotone dates
  deadline : dates Q ≤ T
  source : member Q k
  retained : ∀ p, member Q p → ∀ t, t < T → ¬puts t p → v (t+1) p = v t p
  write : ∀ p, member Q p → ∀ t, t < T → puts t p →
    v (t+1) p = if p = k then goal else v t (inward k p)
  paid : ∀ i, i < Q → ∀ p, member Q p → ∃ t, dates i ≤ t ∧ t < dates (i+1) ∧ puts t p

namespace Sweep
variable {Q T : ℕ} {k : ℤ} {goal : Bool} {v : ℕ → ℤ → Bool} (w : Sweep Q T k goal v)
include w

private theorem last {p : ℤ} (h : member Q p) {i u : ℕ} (hi : i < Q)
    (l : w.dates (i+1) ≤ u) (m : u ≤ T)
    (fresh : ∀ t, w.dates i ≤ t → t < T → w.puts t p → v (t+1) p = goal) :
    v u p = goal := by
  obtain ⟨t,a,c,e⟩ := w.paid i hi p h
  have b : t+1 ≤ u := c.trans_le l
  clear l
  induction u, b using Nat.le_induction with
  | base => exact fresh t a m e
  | succ y le ih =>
    by_cases z : w.puts y p
    · exact fresh y (by omega) m z
    exact (w.retained p h y m z).trans (ih (by omega))

theorem wave (i : ℕ) (hi : i < Q) (p : ℤ) (h : member Q p)
    (near : k - i ≤ p ∧ p ≤ k + i)
    (u : ℕ) (l : w.dates (i+1) ≤ u) (m : u ≤ T) : v u p = goal := by
  induction i generalizing p u with
  | zero =>
    have e : p = k := by omega
    apply w.last h hi l m
    intro t _ e' g
    rw [w.write p h t e' g,ite_eq_left e]
  | succ i ih =>
    apply w.last h hi l m
    intro t r b g
    rw [w.write p h t b g]
    split
    · rfl
    have s := w.source
    apply ih (by omega) (inward k p) _ _ t r b.le
    · unfold member inward at *
      split <;> omega
    unfold inward
    split <;> omega

theorem all (p : ℤ) (h : member Q p) : v T p = goal := by
  have s := w.source
  have u : Q - 1 + 1 = Q := by unfold member at h; omega
  apply w.wave (Q-1) _ p h _ T _ le_rfl
  · omega
  · unfold member at h s
    omega
  rw [u]
  exact w.deadline

end Sweep
end
end Gacs.Paper.Uniform.Template.Eval
