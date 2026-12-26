module

public import Gacs.Paper.Gap15.CycleLink

/-! §16.4 → §19.5. March remains exact even when a previous work period has passed or the decision is being installed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

namespace Cycling

/-- Compute the two March outputs for every phase of the
trajectory. Only the low half of the countdown needs the
actual sibling test even after a cut. -/
theorem progress {u : Input (Cell s)} {z : Counter p₁}
    (a : u.center.age.val = laps d t % s.U) (c : z.val = owed d t)
    (pre : u.center.age.val < s.U-1)
    (gate : owed d t ≤ 65 → (mayMarch u ↔ ready d t)) :
    (marchStep u z).1.age.val = laps d (t+1) % s.U ∧
    (marchStep u z).2.val = owed d (t+1) := by
  obtain ⟨pos,age,time⟩ := wave_clock d t
  rw [marchStep_eq]
  constructor
  · change (march u z).1.age.val = _
    unfold march
    rw [age]
    have iff : (waitStep true z).1 ∧ mayMarch u ↔ owed d t = 1 ∧ ready d t := by
      rw [fires,c]
      by_cases h : owed d t = 1
      · rw [gate (by omega)]
      simp [h]
    simp only [iff]
    split
    · rw [(plus_age pre).1,a,after_one]
      rw [a] at pre
      rw [ite_eq_right pre.ne]
    exact a
  change (resumed u z).val = _
  have iff : (0 < z.val ∧ z.val ≤ pause ∧ ¬mayMarch u) ↔
      owed d t ≤ 65 ∧ ¬ready d t := by
    rw [c,show pause = 65 by rfl]
    by_cases h : owed d t ≤ 65
    · simp [pos,h,gate h]
    simp [h]
  rw [time]
  simp only [resumed,iff]
  split
  · rfl
  simp only [march,waitStep, Bool.not_true,Bool.false_or,decide_eq_true_eq,c,
    ite_eq_right (Nat.ne_of_gt pos)]
  split <;> rfl

/-- On an intact local triple before Finish, none of the
other writes alter the intended evolution of address, color,
age, freeze marks, doom status or March phase. -/
theorem write (q : Quiet i) (w : Cycling b x t i.center.2)
    (side : ∀ j, Control.holds (t+1) (i.side j).2 j)
    (awake : ∀ j, (i.side j).2.death.dying = false)
    (keep : decision i → i.center.2.result.doomed = false)
    (pre : (cells i).center.age.val < s.U-1)
    (gate : owed (dist s x) t ≤ 65 → (mayMarch (cells i) ↔ ready (dist s x) t)) :
    Cycling b x (t+1) (Control.step s i) := by
  have perform := progress (d:=dist s x) (t:=t) (z:=i.center.2.marchWait) w.age w.phase pre gate
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have hold : Control.continuing i (proceed i (fresh p₁)) := ⟨alive,alive⟩
  have stay : ¬ending i := fun z => pre.ne z.1
  rw [q.before pre]
  refine ⟨w.here,w.site,?_,?_,w.bit,?_,?_,q.deeper side awake,rfl⟩
  · change (ageOut i).val = _
    rw [ageOut,ite_eq_right (fun z => z.2 q.cold)]
    exact perform.1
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
  rw [ite_eq_left hold,ite_eq_right stay,march_member i q.here,ite_eq_right (fun z => pre.ne z.1)]
  exact perform.2

end Cycling

end
end Gacs.Paper.Seventeen.Turn
