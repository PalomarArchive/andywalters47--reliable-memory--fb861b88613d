module

public import Gacs.Paper.S13.Missing

/-! D14.1 and Algorithms 14.1–14.2. A timer for a
single invocation of Die(p) with p positive. The first
p consecutive calls announce, the second p kill. A new
run starts with the printed default announcement and a
full timer. No cross-invocation priority is inferred. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

structure Dying where
  self : Bool
  side : Bool → Bool
  deriving Fintype

def watchDying (x : Dying) (present : Bool → Prop) (y : Bool → Dying) : Dying :=
  {x with side := fun j => if present j then (y j).self else x.side j}

/-- Watching takes the previous observation of an
occupied neighbor's own announcement. It does not read
two sites away directly. -/
theorem watched (x : Dying) (present : Bool → Prop) (y : Bool → Dying) (j : Bool) :
    (watchDying x present y).self = x.self ∧
    (present j → (watchDying x present y).side j = (y j).self) ∧
    (¬present j → (watchDying x present y).side j = x.side j) := by
  by_cases h : present j <;> simp [watchDying,h]

structure Timer (p : ℕ) where
  dying : Bool
  wait : Counter p
  deriving Fintype

def fresh (p : ℕ) : Timer p := ⟨false,loaded p⟩
variable {p : ℕ} (x : Timer p)

def killNow := x.dying && (waitStep true x.wait).1

def next := if killNow x then none else
  some (Timer.mk (x.dying || (waitStep true x.wait).1) (waitStep true x.wait).2)

def left :=
  (if x.dying then 0 else p) + (if x.wait.val = 0 then p+1 else x.wait.val)

/-- The first signal can come up only on the timer
action. Announcing death precedes any kill. -/
theorem announce (h : x.dying = false) :
    killNow x = false ∧
    next x = some ⟨decide (x.wait.val = 1), (waitStep true x.wait).2⟩ := by
  have z : (waitStep true x.wait).1 = decide (x.wait.val = 1) := by
    rw [Bool.eq_iff_iff,fires,decide_eq_true_iff]
  simp [killNow,next,h,z]

/-- Even an arbitrarily corrupted counter needs at
most 2p+1 uninterrupted calls. Zero pays one reload. -/
theorem range (pos : 0 < p) : 1 ≤ left x ∧ left x ≤ 2*p+1 := by
  have := x.wait.isLt
  unfold left
  split_ifs <;> omega

/-- The final invocation is exactly the one with a
previous death announcement and one tick remaining. -/
theorem last (pos : 0 < p) :
    (next x = none ↔ left x = 1) ∧
    (next x = none ↔ x.dying = true ∧ x.wait.val = 1) := by
  have a : next x = none ↔ x.dying = true ∧ x.wait.val = 1 := by
    simp only [next,killNow,Bool.and_eq_true,fires]
    split <;> simp_all
  refine ⟨a.trans ?_,a⟩
  unfold left
  cases x.dying <;> simp only [Bool.false_eq_true,ite_false,ite_true,false_and,true_and]
  · split <;> simp <;> omega
  · split <;> omega

/-- Except for the last invocation the remaining
number of calls decreases by exactly one. -/
theorem drops (pos : 0 < p) {y : Timer p} (a : next x = some y) :
    left x = left y + 1 := by
  have := x.wait.isLt
  unfold next at a
  split at a
  · contradiction
  rename_i h
  simp only [killNow,Bool.and_eq_true,fires] at h
  obtain rfl := Option.some.inj a
  by_cases a : x.wait.val = 0
  · simp [left,waitStep,loaded,a,pos.ne']
    omega
  by_cases b : x.wait.val = 1
  · have z : x.dying = false := Bool.eq_false_iff.mpr (fun d => h ⟨d,b⟩)
    simp [left,waitStep,loaded,z,b,pos.ne']
  · have k : x.wait.val - 1 ≠ 0 := by omega
    simp only [left,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,ite_eq_right a,
      ite_eq_right b,ite_eq_right k,Bool.or_false]
    omega

def iterateDie (x : Timer p) : ℕ → Option (Timer p)
  | 0 => some x
  | n+1 => (iterateDie x n).bind next

/-- Starting at the current state, the first kill
takes exactly the displayed number of uninterrupted
invocations. The empty outcome records loss of life. -/
theorem service (pos : 0 < p) (n : ℕ) :
    iterateDie x n = none ↔ left x ≤ n := by
  have a : ∀ m y, iterateDie x m = some y → left x = m + left y := by
    intro m
    induction m with
    | zero =>
      intro y e
      have h : x = y := Option.some.inj e
      simp [h]
    | succ m ih =>
      intro y e
      rw [iterateDie] at e
      cases v : iterateDie x m with
      | none => simp [v] at e
      | some z =>
        simp only [v,Option.bind_some] at e
        have q := ih z v
        have r := drops z pos e
        omega
  induction n with
  | zero => have := range x pos; simp [iterateDie]; omega
  | succ n ih =>
    rw [iterateDie]
    cases v : iterateDie x n with
    | none =>
      have := ih.mp v
      simp
      omega
    | some y =>
      have u := a _ _ v
      have z := range y pos
      simp only [Option.bind_some,(last y pos).1]
      omega

/-- From the default state the kill occurs on the
2p-th call, for every positive p. -/
theorem two_phases (pos : 0 < p) (n : ℕ) :
    iterateDie (fresh p) n = none ↔ 2*p ≤ n := by
  rw [service _ pos]
  simp [left,fresh,loaded,pos.ne',two_mul]

end
end Gacs.Paper.Fourteen
