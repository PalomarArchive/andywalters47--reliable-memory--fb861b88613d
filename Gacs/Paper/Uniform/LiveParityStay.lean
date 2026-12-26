module

public import Gacs.Paper.Uniform.LiveParityShape

/-! §19.1. The eight passes reuse the loaded information
and leave the other seven physical regions alone. In particular
the second side cannot erase the first side's check bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Shape
variable {a : Shape} {x : Trace} {z : ℕ}

theorem untouched (e : vacant k) (b : k ≠ ready) (u : k ≠ a.dst ∨ a.target i ≠ z)
    (r : ℕ) : (a.row z r i).action k = .keep := by
  unfold row thenJob
  split
  · unfold value thenJob
    split
    · apply reduce_keeps e
    exact other _ b
  unfold send thenJob
  split
  · unfold normalize
    split <;> exact sweep_keeps (quiet e) _ _ _ _ _ _
  unfold unload
  split
  next h => exact other _ (u.resolve_right (not_not.mpr h))
  rfl

def Safe (k : ℕ) := vacant k ∧ k ≠ held ∧ k ≠ ready

theorem off (e : Safe k) (u : k ≠ a.dst ∨ 8 ≤ a.target i)
    (r : ℕ) (h : r < a.length) : (a.program r i).action k = .keep := by
  unfold program thenJob
  split
  · unfold load thenJob
    split
    · unfold normalize
      split <;> exact sweep_keeps (quiet e.1) _ _ _ _ _ _
    exact other _ e.2.1
  rename_i g
  have pos : 0 < a.checkCost := by unfold checkCost valueCost;omega
  have l : (r-a.loadCost)/a.checkCost < 8 :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by unfold length at h;omega)
  exact untouched e.1 e.2.2 (u.imp_right (fun v => by omega)) _

variable (p : a.Run x t)
include p

theorem released (e : Safe k) (h : i < a.N) (u : k ≠ a.dst ∨ 8 ≤ a.target i) :
    x (t+a.length) i k = x t i k :=
  Plays.unchanged p e.1.2 h (off e u)

theorem stay (b : i < a.N) (e : a.input i < a.N) (free : External a.src)
    (sep : held ≠ a.dst) (j : z ≤ 8) :
    x (a.moment t z) i held = x t (a.input i) a.src := by
  induction z with
  | zero => exact begin_load p b e free
  | succ z ih =>
    rw [Shape.next]
    refine Eq.trans (Plays.unchanged (step p j) (by decide) b ?_) (ih (by omega))
    intro r _
    exact untouched (by unfold vacant;decide) (by decide) (Or.inl sep) r

theorem stored (h : i < a.N) (e : Safe a.dst) (a₀ : a.target i < z) (j : z ≤ 8) :
    x (t+a.length) i a.dst = x (a.moment t z) i a.dst := by
  rw [← stop]
  generalize r : 8 = u at j ⊢
  have bound : u ≤ 8 := by omega
  clear r
  induction u,j using Nat.le_induction with
  | base => rfl
  | succ u h ih =>
    rw [Shape.next]
    refine Eq.trans (Plays.unchanged (step p bound) e.1.2 ‹i < a.N› ?_) (ih (by omega))
    intro r _
    exact untouched e.1 e.2.2 (Or.inr (by omega)) r

end Shape


end
end Gacs.Paper.Uniform.Live.Parity

