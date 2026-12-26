module

public import Gacs.Paper.S12.Footprint

/-! P.119. The first two lines test zero and at least p.
Literal rule executions have no write to the private timer.
Compare the countdown later required on pp.128,150,167.
The distinction is recorded on #4055. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

def printedWait (p w : ℕ) : Bool × ℕ :=
  if w = 0 then (false,p) else if p ≤ w then (true,w) else (false,w-1)

/-- The printed code repeats every tick after loading
p, since it never visits the decrement branch. -/
theorem always_ready {p : ℕ} (pos : 0 < p) :
    printedWait p 0 = (false,p) ∧ printedWait p p = (true,p) := by
  simp [printedWait,pos.ne']

/- A Wait value counts eligible steps left before a
write, including the current step. Zero reloads, as in
the printed code. Timers start at p and are reloaded
after firing. A false invocation guard cancels a
consecutive requirement. A guard inside the action is
evaluated only when it fires. -/
abbrev Counter (p : ℕ) := Fin (p+1)
def loaded (p : ℕ) : Counter p := ⟨p,Nat.lt_succ_self _⟩
def waitStep {p : ℕ} (active : Bool) (w : Counter p) : Bool × Counter p :=
  if !active || w.val = 0 then (false,loaded p)
  else if w.val = 1 then (true,loaded p)
  else (false,⟨w.val-1,by omega⟩)

variable {p : ℕ} (w : Counter p)

/-- Cancelling a call resets its delay without
executing the delayed rule. -/
theorem cancel : waitStep false w = (false,loaded p) := by simp [waitStep]

/-- An active call executes exactly when its
remaining count is one. -/
theorem fires : (waitStep true w).1 = true ↔ w.val = 1 := by
  simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split
  · simp_all
  · split <;> simp_all

/-- A successful action reloads the full delay. -/
theorem reload {w : Counter p} (hit : (waitStep true w).1 = true) :
    (waitStep true w).2 = loaded p := by simp [waitStep,(fires w).mp hit]

def continuous (p : ℕ) : ℕ → Counter p
  | 0 => loaded p
  | n+1 => (waitStep true (continuous p n)).2

/-- During the first p consecutive calls the timer
decreases by one per call until it is ready to act. -/
theorem countdown {n : ℕ} (before : n < p) : (continuous p n).val = p-n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (by omega)
    rw [continuous]
    simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,ih,
      ite_eq_right (by omega : ¬p-n=0),ite_eq_right (by omega : ¬p-n=1)]
    omega

/-- The first execution from a full timer is exactly
the p-th invocation, including the case p=1. -/
theorem first_action {n : ℕ} (before : n < p) :
    (waitStep true (continuous p n)).1 = true ↔ n+1=p := by
  rw [fires,countdown before]
  omega

/-- Every block of p uninterrupted invocations starts
with the same timer. -/
theorem periodic (pos : 0 < p) (n : ℕ) : continuous p (p+n) = continuous p n := by
  induction n with
  | zero =>
    rw [add_zero]
    have eq : p-1+1=p := by omega
    exact (congrArg (continuous p) eq).symm.trans
      (reload ((first_action (by omega : p-1 < p)).mpr eq))
  | succ n ih =>
    rw [← Nat.add_assoc,continuous,continuous,ih]

/-- In any uninterrupted sequence the rule executes
at exactly the positive multiples of its delay, counting
the first call as one. -/
theorem schedule (pos : 0 < p) (n : ℕ) :
    (waitStep true (continuous p n)).1 = true ↔ p ∣ n+1 := by
  by_cases h : n < p
  · rw [first_action h]
    exact ⟨fun e => e ▸ dvd_refl _,fun d => le_antisymm h (Nat.le_of_dvd (by omega) d)⟩
  · have d : n-p < n := by omega
    have t : p+(n-p) = n := by omega
    rw [← t,periodic pos,schedule pos (n-p),Nat.add_assoc]
    exact Nat.dvd_add_iff_right (dvd_refl p)
termination_by n

end
end Gacs.Paper.Twelve
