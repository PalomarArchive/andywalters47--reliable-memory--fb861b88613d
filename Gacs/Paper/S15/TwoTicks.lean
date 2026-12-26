module

public import Gacs.Paper.S15.TwoGuards

/-! Pp.156–157. Two members on the
same row, with their actual delayed control
and two-phase death outputs. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (i : ℤ)

def endWait := continuous p₂ (spent n i)

/-- The count of exposed reads grows
exactly when Control sees the edge. -/
theorem spent_step :
    (atFront n i → spent (n+1) i = spent n i + 1) ∧
    (¬atFront n i → spent n i = 0 ∧ spent (n+1) i = 0) := by
  simp only [atFront,spent]
  omega

/-- Including the waiting site's restart
on its last inactive tick, each timer
reads the current guard and updates
according to the consecutive-call rule. -/
theorem end_die_timer (h : endLive n i) (b : i ≤ 1) :
    endTick (n+1) i = if decayCall (endView a n i) then
      (endTick n i).bind next else some (fresh p₂) := by
  split
  · rename_i t
    have k := (being_exposed a n i h b).2.mp t
    rw [endTick,(spent_step n i).1 k,iterateDie]; rfl
  rename_i t
  have k := (being_exposed a n i h b).2.not.mp t
  rw [endTick,((spent_step n i).2 k).2]
  rfl

/-- At both positions the flag and
the Healing and delayed Control records
are precisely the fields Control produces.
A surviving step does not need to issue
a fresh Decaying write. -/
theorem end_control_timer (h : endLive n i) (b : i ≤ 1) :
    control (endView a n i) (endWait n i) =
      ((endRow a (n+1) i).healing,(endRow a (n+1) i).decaying,endWait (n+1) i) := by
  have c := front_control a n i h b (endWait n i)
  refine Prod.ext c.1 (Prod.ext (c.2.trans ?_) ?_)
  · simp [endRow,b]
  by_cases k : atFront n i
  · have f := (being_exposed a n i h b).1.mpr k
    rw [(slow_decay _ _ f).2.2,endWait,endWait,(spent_step n i).1 k,continuous]
  have f := (being_exposed a n i h b).1.not.mpr k
  have d := ((spent_step n i).2 k).2
  simp only [Fourteen.control,f,ite_false]
  rw [show endWait (n+1) i = loaded p₂ by rw [endWait,d]; rfl]
  split <;> simp [waitStep]

/-- The adjacent cells on this row use
exactly the death phases and next letter
prescribed by Algorithm 15.1. -/
theorem end_decay (h : endLive n i) (b : i ≤ 1) :
    ∃ y, endTick n i = some y ∧ (endRow a n i).dying.self = y.dying ∧
      ((endRow a (n+1) i).toCell,endTick (n+1) i) = decay (endView a n i) y := by
  have v := end_die_timer a n i h b
  cases k : endTick n i with
  | none => exact False.elim ((out_at n i h.1).mp k h)
  | some y =>
    refine ⟨y,rfl,by simp [endRow,k],?_⟩
    rw [k] at v
    have z : (endView a n i).center.toCell = tile a delta (i+10) := (end_alive a _ _ h).1
    rw [decay]
    split
    · rename_i e
      simp only [e,ite_true,Option.bind_some] at v
      rw [dieAction,z]
      cases r : next y with
      | none =>
        rw [r] at v
        have c := (out_at _ _ h.1).mp v
        simp only [v,endRow,ite_eq_right c]
      | some j =>
        rw [r] at v
        have c : endLive (n+1) i := by
          by_contra d
          exact (Option.some_ne_none _) (v.symm.trans ((out_at _ _ h.1).mpr d))
        rw [v,(end_alive _ _ _ c).1]
    rename_i e
    rw [ite_eq_right e] at v
    have c : endLive (n+1) i := by
      by_contra d
      exact (Option.some_ne_none _) (v.symm.trans ((out_at _ _ h.1).mpr d))
    rw [v,z,(end_alive _ _ _ c).1]

end
end Gacs.Paper.Fifteen
