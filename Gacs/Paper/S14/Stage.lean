module

public import Gacs.Paper.S14.Forward

/-! §14.4, (14.3)–(14.4). The stage fields are
written on equality with the previous end. The size
can be measured again after that date, so the size
at the start is an explicit argument to the schedule. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

abbrev GSize (s : Level) := Fin (5*s.Q+1)
abbrev FinishAge (s : Level) := Fin (s.U+5*s.plan.R*s.Q)

def stageUntil (a : Age s) (n : GSize s) : FinishAge s :=
  ⟨a.val + s.plan.R*n.val,by
    have h := Nat.mul_le_mul_left s.plan.R (show n.val ≤ 5*s.Q by omega)
    rw [show s.plan.R * (5*s.Q) = 5*s.plan.R*s.Q by ring] at h
    omega⟩

def stageUpdate (x : Cell s) : Cell s :=
  if x.kind = .germ ∧ x.age.val = x.stageEnd.val then
    {x with stageStart := x.age, stageEnd := stageUntil x.age x.size}
  else x

/-- At the indicated last date, the next stage
starts there and its duration is R times the old
size. No completion before U is inferred here. -/
theorem duration (x : Cell s) (k : x.kind = .germ) (m : x.age.val = x.stageEnd.val) :
    (stageUpdate x).stageStart.val = x.stageEnd.val ∧
    (stageUpdate x).stageEnd.val = x.stageEnd.val + s.plan.R*x.size.val := by
  simp [stageUpdate,k,m,stageUntil]

/-- A nonempty germ has at least 21 age steps
before growth in its new stage, and an integral
one-tenth computation interval. -/
theorem stage_positive (n : GSize s) (v : 0 < n.val) :
    21 ≤ s.plan.R*n.val/10 ∧ 10*(s.plan.R*n.val/10) = s.plan.R*n.val := by
  have p := s.plan.large
  have r : 210 ≤ s.plan.R := Nat.le_of_dvd (by omega)
    (dvd_trans (dvd_mul_right _ _) s.plan.aligned)
  have l := Nat.le_mul_of_pos_right s.plan.R v
  have d := dvd_mul_of_dvd_left (divisions s).2.1 n.val
  omega

/-- Under (14.4), a cell received as size zero
has no growth ages until the next stage change. -/
theorem stage_empty (x : Cell s) (h : x.size.val = 0)
    (m : x.stageEnd = stageUntil x.stageStart x.size) : ¬gGrowing x := by
  simp [gGrowing,m,h,stageUntil]

/-- At a germ stage boundary itself a nonzero
initial size cannot be in the growth portion, and
neither can a zero initial size. -/
theorem computation (x : Cell s) (k : x.kind = .germ)
    (m : x.age.val = x.stageEnd.val) : ¬gGrowing (stageUpdate x) := by
  by_cases z : x.size.val = 0
  · apply stage_empty
    · simp [stageUpdate,k,z,m]
    · simp [stageUpdate,k,m]
  · have w := (stage_positive x.size (by omega)).1
    simp only [stageUpdate,k,m,and_self,ite_true,gGrowing,stageUntil]
    omega

end
end Gacs.Paper.Fourteen
