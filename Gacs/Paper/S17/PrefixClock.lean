module

public import Gacs.Paper.S17.RearLine

/-! 17.2 → Waiting. Use the same two classes of physical edge logs as the meeting calculation, stopped at an earlier service observation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

variable {pulse : S → Bool} {e : ℕ}

/-- Each observation time may stop the existing two writer histories.
No grant after the settled date is needed. -/
structure PrefixClock (A : Scene s S D) (pulse : S → Bool) (o : ℤ) (rim : Rims s)
    (a d t : Time) : Prop where
  old : ∀ i, i+1 < s.Q → i+1 < rim.L ∨ rim.R ≤ i →
    ∀ v, a ≤ v → v ≤ t → edgeLog A pulse o a v i
  issued : ∀ i, i+1 < s.Q → ∀ u, u ≤ d → (received A (baseAt A o i) a u true ∨
    received A (baseAt A o (i+1)) a u false) → ∀ v, u ≤ v → v ≤ t → edgeLog A pulse o u v i

namespace PrefixClock
variable (h : PrefixClock A pulse o rim a d t)
include h

/-- On a newly introduced physical edge the actual receipt direction
selects the correct writer log. A later endpoint need not yet be the
final post-healing row. -/
theorem from_grant (iq : i < s.Q) (eq : e < s.Q)
    (pos : near A (baseAt A o i) j = baseAt A o e)
    (q₀ : received A (baseAt A o i) a u j) (ud : u ≤ d)
    (ub : u ≤ b) (bt : b ≤ t) (g : Gap15.neighborsAt A (baseAt A o i) j u) :
    Gap15.neighborsAt A (baseAt A o i) j b := by
  unfold Gap15.neighborsAt at g ⊢
  rw [pos] at g ⊢
  cases j
  · have p : near A (near A (baseAt A o i) false) true = baseAt A o i := Gap15.back_site A _ false
    rw [pos,forward_site] at p
    have key := base_unique p
    subst i
    exact Thirteen.swap _ _ true ((h.issued e iq u ud (Or.inr q₀) b ub bt).kept
      (Thirteen.swap _ _ false g))
  rw [forward_site] at pos
  have key := base_unique pos
  subst e
  exact (h.issued i eq u ud (Or.inl q₀) b ub bt).kept g

/-- The original shoulder link persists on either side, including
observations during the service of an interior opening. -/
theorem from_shoulder (start : OldRow A o rim a) (iq : i < s.Q) (eq : e < s.Q)
    (pos : near A (baseAt A o i) j = baseAt A o e)
    (part : (i < rim.L ∧ e < rim.L) ∨ (rim.R ≤ i ∧ rim.R ≤ e))
    (ab : a ≤ b) (bt : b ≤ t) :
    Gap15.neighborsAt A (baseAt A o i) j b := by
  unfold Gap15.neighborsAt
  rw [pos]
  cases j
  · have p : near A (near A (baseAt A o i) false) true = baseAt A o i := Gap15.back_site A _ false
    rw [pos,forward_site] at p
    have key := base_unique p
    subst i
    exact Thirteen.swap _ _ true ((h.old e iq (by omega) b ab bt).kept
      (start.links e iq (by omega)))
  rw [forward_site] at pos
  have key := base_unique pos
  subst e
  exact (h.old i eq (by omega) b ab bt).kept (start.links i eq (by omega))

end PrefixClock

end
end Gacs.Paper.Seventeen
