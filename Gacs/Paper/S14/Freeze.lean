module

public import Gacs.Paper.S14.Successive

/-! Condition 14.10 and literal Algorithm 14.17.
The two cfor loops are priority choices. The
second left test has priority even if the pointer's
sign does not agree with that direction. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

abbrev Pin := ↥(Set.Icc (-(reach:ℤ)) (reach:ℤ))
def blank : Pin := ⟨0,by decide⟩

/-- Also fixes the one place where the equation of `blank` is generated. -/
theorem blank_val : blank.val = 0 := by simp only [blank]

def mark (j : Bool) : Pin :=
  ⟨sign j,by cases j <;> decide⟩

def running (z : Pin) := 1 ≤ |z.val| ∧ |z.val| < reach

def transfer (z : Pin) (j : Bool) (h : running z) : Pin :=
  ⟨z.val + sign j,by
    have d := abs_lt.mp h.2
    rw [Set.mem_Icc]
    cases j <;> simp [sign] <;> omega⟩

def fromSide (L R : Pin) : Option Pin :=
  if a : running L then some (transfer L false a)
  else if b : running R then some (transfer R true b)
  else none

def thaw (signal : Option Pin) (old : Pin) (w : Counter coolTime) : Pin × Counter coolTime :=
  match signal with
  | some z => (z,loaded coolTime)
  | none =>
    let b := waitStep true w
    (if b.1 then blank else old,b.2)

def freezeRaw (L x R : Pin) (w : Counter coolTime) :=
  thaw (fromSide L R) x w

/-- The left-hand test wins whenever the left
value has eligible magnitude. The sign is not
part of the written test. -/
theorem from_left (L x R : Pin) (w : Counter coolTime) (l : running L) :
    (freezeRaw L x R w).1.val = L.val-1 ∧
    (freezeRaw L x R w).2 = loaded coolTime := by
  simp [freezeRaw,fromSide,l,transfer,thaw,sign,sub_eq_add_neg]

/-- The right-hand test propagates if it alone
has eligible magnitude. -/
theorem from_right (L x R : Pin) (w : Counter coolTime) (l : ¬running L) (r : running R) :
    (freezeRaw L x R w).1.val = R.val+1 ∧
    (freezeRaw L x R w).2 = loaded coolTime := by
  simp [freezeRaw,fromSide,l,r,transfer,thaw,sign]

/-- Without a usable signal, the old value
persists unless the delayed reset is due. -/
theorem from_neither (L x R : Pin) (w : Counter coolTime) (l : ¬running L) (r : ¬running R) :
    (freezeRaw L x R w).1.val = (if w.val = 1 then 0 else x.val) := by
  simp [freezeRaw,fromSide,l,r,thaw,fires]
  split <;> rfl

variable {s : Level} (u : Input (Cell s))

def discrepancy (j : Bool) :=
  exposed u j ∧ ¬consistentTime u.center (u.side j)

def freeze (w : Counter coolTime) :=
  thaw (if discrepancy u false then some (mark false)
    else if discrepancy u true then some (mark true)
    else fromSide (u.side false).frozen (u.side true).frozen) u.center.frozen w

/-- The first active defective side is marked
immediately with that sign. In particular there is
no delay for propagation or initial detection. -/
theorem freezes_here (w : Counter coolTime) (j : Bool) (a : discrepancy u j)
    (p : j = true → ¬discrepancy u false) :
    freeze u w = (mark j,loaded coolTime) := by
  cases j
  · simp [freeze,a,thaw]
  · simp [freeze,a,p,thaw]

/-- In a row without any exposed edge at this
site, the remaining rules are precisely the
two-neighbor propagation and delayed reset. -/
theorem freeze_propagates (w : Counter coolTime) (h : ∀ j, ¬exposed u j) :
    freeze u w = freezeRaw (u.side false).frozen u.center.frozen (u.side true).frozen w := by
  simp [freeze,freezeRaw,discrepancy,h]

end
end Gacs.Paper.Fourteen
