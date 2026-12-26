module

public import Gacs.Paper.S17.WaveLive

/-! 17.2 → healthy crossing. Check the precise third-party guard inputs to March and propagate the closed clock formula through the actual scheduled write. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

/-- A projected member of the synchronous trajectory. Fields
not listed here are the actual remaining control tracks. -/
structure Good (x : ℤ) (t : ℕ) (z : D s) : Prop where
  here : z.kind = .member
  site : z.core.val.addr.val = x
  age : z.core.val.age.val = since s (dist s x) t
  live : z.core.val.doomed = false
  bit : z.core.val.color = false
  cold : z.core.val.frozen.val = 0
  phase : z.marchWait.val = owed (dist s x) t
  record : z.result.color = false
  deep : ∀ j, Control.holds (t+1) z j
  awake : z.death.dying = false

/-- Compute the two March outputs for every phase of the
trajectory. Only the low half of the countdown needs the
actual sibling test before the first cut. -/
theorem progress {u : Input (Cell s)} {z : Counter p₁}
    (a : u.center.age.val = since s d t) (c : z.val = owed d t)
    (pre : u.center.age.val < s.U-1)
    (gate : owed d t ≤ 65 → (mayMarch u ↔ ready d t)) :
    (marchStep u z).1.age.val = since s d (t+1) ∧
    (marchStep u z).2.val = owed d (t+1) := by
  obtain ⟨pos,age,time⟩ := wave_clock d t
  rw [marchStep_eq]
  constructor
  · change (march u z).1.age.val = _
    unfold march since at *
    rw [age]
    have iff : (waitStep true z).1 ∧ mayMarch u ↔ owed d t = 1 ∧ ready d t := by
      rw [fires,c]
      by_cases h : owed d t = 1
      · rw [gate (by omega)]
      simp [h]
    simp only [iff]
    split
    · rw [(plus_age pre).1,a]
      omega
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
theorem write (q : Quiet i) (w : Good x t i.center.2)
    (side : ∀ j, Control.holds (t+1) (i.side j).2 j)
    (awake : ∀ j, (i.side j).2.death.dying = false)
    (after : s.process < (cells i).center.age.val)
    (pre : (cells i).center.age.val < s.U-1)
    (gate : owed (dist s x) t ≤ 65 → (mayMarch (cells i) ↔ ready (dist s x) t)) :
    Good x (t+1) (Control.step s i) := by
  have perform := progress (d:=dist s x) (t:=t) (z:=i.center.2.marchWait) w.age w.phase pre gate
  have skip : ¬decision i := fun z => after.ne z.1.symm
  have alive : i.center.2.kind.live := by rw [q.here]; trivial
  have hold : Control.continuing i (proceed i (fresh p₁)) := ⟨alive,alive⟩
  have stay : ¬ending i := fun z => pre.ne z.1
  rw [q.before pre]
  refine ⟨w.here,w.site,?_,?_,w.bit,?_,?_,w.record,q.deeper side awake,rfl⟩
  · change (ageOut i).val = _
    rw [ageOut,ite_eq_right (fun z => z.2 q.cold)]
    exact perform.1
  · change (if decision i then i.center.2.result.doomed else headDoom i) = false
    rw [ite_eq_right skip]
    exact headDoom_false i (same_neighbors i false w.live (fun j _ => q.active j))
  · change (if i.center.2.kind = .member then (freezeStep i).pin else
      if i.center.2.kind.live then Fourteen.blank else (cells i).center.frozen).val = 0
    rw [ite_eq_left q.here]
    exact q.stays_clear
  change (if Control.continuing i (proceed i (fresh p₁)) then
    if ending i then loaded p₁ else marchClock i else Control.startMarch (proceed i (fresh p₁)).kind).val = _
  rw [ite_eq_left hold,ite_eq_right stay,march_member i q.here,ite_eq_right (fun z => pre.ne z.1)]
  exact perform.2

end
end Gacs.Paper.Seventeen.Turn
