module

public import Gacs.Paper.Gap15.CycleWrite

/-! §17.2 → §19.5. Each Finish is permitted at exactly its scheduled increment by the old and new neighbors, including after any number of wraps. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

namespace Cycling

/-- A final age cannot be part of the initial blocked front. -/
theorem last_ready (a : Cycling b x t v) (last : v.core.val.age.val = s.U-1) :
    ready (dist s x) t := by
  by_contra h
  have z : laps (dist s x) t = 0 := by unfold laps; unfold ready at h; omega
  rw [a.age,clockAt,z,Nat.zero_mod] at last
  have := Fifteen.long_age s
  omega

/-- At a final-age read with the low timer, the closer
neighbor has crossed and the farther one is just about to.
The existing safe-cut test sees both, using the actual ports. -/
theorem released (ok : rowAt b r t)
    (last : (r x).2.core.val.age.val = s.U-1)
    (low : (r x).2.marchWait.val ≤ 65) : safeCut (triple r x) := by
  intro _ _ j _ _ link
  have e := within ok link
  have go := (ok x).last_ready last
  rw [(ok x).phase] at low
  rw [(ok x).age,clockAt] at last
  rcases adjacent_dist s e with f|f
  · refine .inr ⟨(orientation (ok x) (ok _)).mpr (by omega),?_⟩
    change (r (x+sign j)).2.core.val.age.val = _
    rw [(ok _).age,clockAt,f,(hot low).2.1 go]
    exact last
  refine .inl ⟨(orientation (ok _) (ok x)).mpr (by omega),?_⟩
  change (r (x+sign j)).2.core.val.age.val = _
  have z := ((hot low).1 (by omega)).mpr go
  rw [(ok _).age,clockAt,show dist s (seat s (x+sign j)) =
    dist s (seat s x)-1 by omega,z,after_one,ite_eq_left last]

/-- On both branches the counter is charged the same
one unit. When not clear for Finish it must still be
in the high half, where March gives the same countdown. -/
theorem lasts (q : Quiet i) (w : Cycling b x t i.center.2)
    (side : ∀ j, Control.holds (t+1) (i.side j).2 j)
    (awake : ∀ j, (i.side j).2.death.dying = false)
    (keep : decision i → i.center.2.result.doomed = false)
    (last : (cells i).center.age.val = s.U-1)
    (due : i.center.2.marchWait.val ≠ 1)
    (release : i.center.2.marchWait.val ≤ 65 → safeCut i) :
    Cycling b x (t+1) (Control.step s i) := by
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have hold : Control.continuing i (proceed i (fresh p₁)) := ⟨alive,alive⟩
  have stay : ¬ending i := fun z => due (z.2.2.2.2.2.1 q.here w.live)
  obtain ⟨positive,a,p⟩ := wave_clock (dist s x) t
  have no : owed (dist s x) t ≠ 1 := w.phase.symm.trans_ne due
  have go := w.last_ready last
  rw [q.held stay]
  refine ⟨w.here,w.site,?_,?_,w.bit,?_,?_,q.deeper side awake,rfl⟩
  · change (ageOut i).val = _
    rw [ageOut,ite_eq_right (fun z => z.2 q.cold),movement,marchStep_eq]
    change (Thirteen.march (cells i) i.center.2.marchWait).1.age.val = _
    rw [Thirteen.stationary _ _ (.inr last)]
    simp only [no,false_and,ite_false] at a
    unfold clockAt
    rw [a]
    exact w.age
  · change (if decision i then i.center.2.result.doomed else headDoom i) = false
    split
    · exact keep ‹_›
    exact headDoom_false i (same_neighbors i false w.live (fun j _ => q.active j))
  · change (if i.center.2.kind = .member then (freezeStep i).pin else
      if i.center.2.kind.live then Fourteen.blank else (cells i).center.frozen).val = 0
    rw [ite_eq_left q.here]
    exact q.stays_clear
  change (if Control.continuing i (proceed i (fresh p₁)) then
    if ending i then loaded p₁ else marchClock i else Control.startMarch (proceed i (fresh p₁)).kind).val = _
  have same : marchClock i = (waitStep true i.center.2.marchWait).2 := by
    rw [march_member i q.here]
    split
    · rfl
    rename_i h
    have hi : ¬ i.center.2.marchWait.val ≤ pause :=
      fun a => h ⟨last,q.here,w.live,q.cold,release a⟩
    rw [movement,marchStep_eq]
    change resumed _ _ = _
    rw [resumed,ite_eq_right (fun m => hi m.2.1)]
    rfl
  rw [ite_eq_left hold,ite_eq_right stay,same,p]
  simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,w.phase,
    no,go,not_true_eq_false,and_false,ite_false,ite_eq_right positive.ne']

end Cycling

end
end Gacs.Paper.Seventeen.Turn
