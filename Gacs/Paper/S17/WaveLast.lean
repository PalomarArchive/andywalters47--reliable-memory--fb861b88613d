module

public import Gacs.Paper.S17.WaveViews

/-! §17.2 → paid crossing. Every blocked member first consumes the high half of its original March charge. Its remaining observations stay available for the true cut. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

def turn : ℕ := 8844
variable {z : ℤ → Control.S s}

/-- The first member whose last-age count has entered
the low half is at the center. Both of its actual neighbors
have reached that age by then. -/
theorem released (prior : full z t) (pre : t < turn)
    (last : (z x).2.core.val.age.val = s.U-1)
    (low : (z x).2.marchWait.val ≤ 65) : safeCut (triple z x) := by
  have room : 67 ≤ s.U := by have := (stages s).1; unfold Level.U; omega
  have g : dist s (seat s x) = 0 ∧ 8778 ≤ t := by
    rw [(prior x).age] at last
    rw [(prior x).phase] at low
    unfold turn at pre
    unfold since origin laps at last
    unfold owed at low
    split_ifs at low <;> omega
  intro _ _ r _ _ linked
  have e := within prior linked
  have h := adjacent_dist s e
  have near : dist s (seat s (x+sign r)) = 1 := by omega
  refine .inr ⟨(orientation (prior x) (prior _)).mpr (by omega),?_⟩
  change (z (x+sign r)).2.core.val.age.val = _
  rw [(prior _).age,near]
  unfold turn at pre
  unfold since origin laps
  omega

/-- No other member can be due at the first actual reset. -/
theorem charged_last (prior : full z t) (pre : t < turn)
    (last : (z x).2.core.val.age.val = s.U-1)
    (due : (z x).2.marchWait.val = 1) : t+1 = turn ∧ dist s (seat s x) = 0 := by
  have room : 67 ≤ s.U := by have := (stages s).1; unfold Level.U; omega
  rw [(prior x).age] at last
  rw [(prior x).phase] at due
  unfold turn at *
  unfold since origin laps at last
  unfold owed at due
  split_ifs at due <;> omega

/-- On both branches the counter is charged the same
one unit. When not clear for Finish it must still be
in the high half, where March gives the same countdown. -/
theorem lasts (q : Quiet i) (w : Good x t i.center.2)
    (side : ∀ j, Control.holds (t+1) (i.side j).2 j)
    (awake : ∀ j, (i.side j).2.death.dying = false)
    (after : s.process < (cells i).center.age.val)
    (last : (cells i).center.age.val = s.U-1)
    (due : i.center.2.marchWait.val ≠ 1)
    (release : i.center.2.marchWait.val ≤ 65 → safeCut i) :
    Good x (t+1) (Control.step s i) := by
  have skip : ¬decision i := fun z => after.ne z.1.symm
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have hold : Control.continuing i (proceed i (fresh p₁)) := ⟨alive,alive⟩
  have stay : ¬ending i := fun z => due (z.2.2.2.2.2.1 q.here w.live)
  obtain ⟨positive,a,p⟩ := wave_clock (dist s x) t
  have no : owed (dist s x) t ≠ 1 := w.phase.symm.trans_ne due
  have room : 67 ≤ s.U := by have := (stages s).1; unfold Level.U; omega
  have go : ready (dist s x) t := by
    rw [show (cells i).center.age.val = _ from w.age] at last
    unfold since origin laps at last
    unfold ready
    omega
  rw [q.held stay]
  refine ⟨w.here,w.site,?_,?_,w.bit,?_,?_,w.record,q.deeper side awake,rfl⟩
  · change (ageOut i).val = _
    rw [ageOut,ite_eq_right (fun z => z.2 q.cold),movement,marchStep_eq]
    change (Thirteen.march (cells i) i.center.2.marchWait).1.age.val = _
    rw [Thirteen.stationary _ _ (.inr last)]
    simp only [no,false_and,ite_false] at a
    unfold since
    rw [a]
    exact w.age
  · change (if decision i then i.center.2.result.doomed else headDoom i) = false
    rw [ite_eq_right skip]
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

end
end Gacs.Paper.Seventeen.Turn
