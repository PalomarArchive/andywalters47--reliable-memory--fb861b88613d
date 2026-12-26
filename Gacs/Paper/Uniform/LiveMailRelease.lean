module

public import Gacs.Paper.Uniform.LiveMailSource

/-! §18.3. Exactly one new issue for each source during a
sweep. The next sweep cannot start by confusing an old
adjacent acknowledgment with a new posting. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

namespace Posting
variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}
  {g : Data} {t : ℕ} (p : Posting s k f u g t j)
include p

private theorem trigger (start : (t:ℤ)+1 = (s.Q:ℤ)-j) : release s u k f = true := by
  have a := p.bounds
  unfold within at a
  rw [release,p.position,Bool.or_eq_true]
  by_cases e : j+1 = s.Q
  · left
    rw [Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr ((leading _ _ _).mpr (by omega)),?_⟩
    have back := p.empty (.inl (by unfold rank;omega))
    rw [turnFree,back]
    obtain ⟨_|g',old⟩ := p.atStart e (by omega)
    · rw [old];rfl
    have seam := p.cross.trans (ite_eq_left e)
    have z : within s 0 := by unfold within;omega
    have click := completedFront seam (a:=mark s k true g' 0) old rfl (target _ _ _ z)
    rw [click,Bool.or_true];rfl
  right
  have atNext : within s (j+1) := by unfold within; omega
  have step : rank s t (j+1) = j+1 := by unfold rank; omega
  rw [p.ahead (.inr atNext.2),stream,step,ite_eq_left (by omega)]
  change (((mark s k _ g (j+1)).target:ℤ) == place s k j+dir k) = true
  rw [target _ _ _ atNext,sweep,beq_self_eq_true]

private theorem quiet (start : (t:ℤ)+1 ≠ (s.Q:ℤ)-j)
    (empty : j < rank s t j ∨ rank s t j < 0) : release s u k f = false := by
  have a := p.bounds
  have b := p.time
  unfold within at a
  unfold period at b
  have t1 : j+1 < s.Q := by unfold rank at *; omega
  have off : (place s k j == endAddr s k) = false :=
    beq_eq_false_iff_ne.mpr (mt (leading _ _ _).mp (by omega))
  rw [release,p.position,off,Bool.false_and,Bool.false_or,p.ahead (.inr t1),stream]
  split
  next bound =>
    have y : within s (rank s t (j+1)) := ⟨bound.1,bound.2.2⟩
    change (((mark s k _ g (rank s t (j+1))).target:ℤ) == place s k j+dir k) = false
    rw [target _ _ _ y,← sweep,beq_eq_false_iff_ne]
    intro h
    have l := (unique _ _ _ _).mp h
    unfold rank at *
    omega
  rfl

theorem step : source s u k f = stream s k g (t+1) j := by
  have a := p.bounds
  unfold within at a
  rw [stream,decide_eq_false (show j ≠ s.Q by omega)]
  by_cases e : 0 ≤ rank s t j ∧ rank s t j ≤ j
  · have h := p.head e
    by_cases w : rank s (t+1) j = rank s t j
    · obtain ⟨ok,wait⟩ := p.aheadNext e w
      rw [w,ite_eq_left (by omega)]
      exact Sending.held h ok wait
    have dec : rank s (t+1) j = rank s t j-1 := by unfold rank at *; omega
    obtain ⟨ok,yes⟩ := p.aheadSame e (by omega)
    by_cases l : rank s (t+1) j < 0
    · rw [ite_eq_right (by omega)]
      have last : ((mark s k false g (rank s t j)).target:ℤ) = endAddr s (!k) := by
        rw [target _ _ _ (by unfold within;omega),show rank s t j = 0 by omega]
        cases k <;> simp [place,endAddr]
      exact Sending.endMark h ok yes last (p.empty (.inr l))
    have cur : within s (rank s t j) := by unfold within; omega
    have old : within s (rank s (t+1) j) := by unfold within; omega
    rw [ite_eq_left (by omega)]
    exact p.toSending.previous h ok yes (p.previous (by omega))
      (compare _ _ _ _ _ old cur (by omega)).2 (by omega)
  have off := p.blank (by omega)
  by_cases y : (t:ℤ)+1 = (s.Q:ℤ)-j
  · have r : rank s (t+1) j = j := by unfold rank; omega
    rw [r,ite_eq_left (by omega),p.toSending.inject off (p.trigger y),p.written y]
  rw [ite_eq_right (by unfold rank at *; omega)]
  exact p.toSending.gap off (p.empty (by unfold rank at *; omega)) (p.quiet y (by omega))

end Posting

end
end Gacs.Paper.Uniform.Live.Mail




