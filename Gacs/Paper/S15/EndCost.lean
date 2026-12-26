module

public import Gacs.Paper.S15.Adjusted

/-! Test (15.11) exactly at 3τ₂ on the
unit grid. The timing objection concerns
the printed proof by Control-decay and
Decay, without a claim concerning all
the other assumptions of Lemma 15.12. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s)

def paidEnd (n : ℕ) (i : ℤ) :=
  let u := endView a n i
  let nextRow := endRow a (n+1) i
  ¬purge (repairCells u) u.center.depth ∧
    control u (endWait n i) = (nextRow.healing,nextRow.decaying,endWait (n+1) i) ∧
    ∃ y, endTick n i = some y ∧ u.center.dying.self = y.dying ∧
      (nextRow.toCell,endTick (n+1) i) = decay u y

def boundDate := 3*(p₂+1)

/-- A marked member that remains
exposed cannot serve as the active donor
of a new Heal.passive action. -/
theorem marked_no_heal (n : ℕ) (i : ℤ) (b : i ≤ 1)
    (u : Ten.Input (Repair s)) (j : Bool) (h : u.side j = endRow a n i) :
    ¬acceptHeal u j := by
  intro z
  have k := z.2.2.1
  simp [h,endRow,b] at k

/-- At 3τ₂ the adjusted edge has
advanced zero cells instead of the
required one. On both sites through
that date the local guard and timer
tests above hold whenever the site is
still alive. The left site dies first. -/
theorem end_delay :
    let z := fun n => adjustedR (endRow a n) (actualEdge n)
    (∀ n < boundDate, ∀ i ≤ 1, endLive n i → paidEnd a n i) ∧
    actualEdge 0 = 0 ∧ actualEdge boundDate = 1 ∧
    z boundDate - z 0 = 0 ∧
    z boundDate - z 0 < (↑(boundDate/(3*(p₂+1))) : ℤ) := by
  dsimp only
  have h : boundDate < 4*p₂ := by decide
  rw [adjusted_stays a _ h,adjusted_stays a 0 (by decide)]
  refine ⟨fun n _ i b v => ?_,by decide,by decide,by decide,by decide⟩
  exact ⟨(no_fast_death a n i v b).2,end_control_timer a n i v b,end_decay a n i v b⟩

/-- Even the smaller wait of an
already marked exposed member requires
more than the claimed τ₀ at unit timing.
The first deadline above occurs during
the second such wait. -/
theorem slower_than_tau_zero :
    iterateDie (fresh p₂) (p₀+1) ≠ none ∧
    2*p₂ ≤ boundDate ∧ boundDate < 4*p₂ := by
  rw [Ne,two_phases (by decide)]
  decide

end
end Gacs.Paper.Fifteen
