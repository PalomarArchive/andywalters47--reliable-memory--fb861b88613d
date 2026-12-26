module

public import Gacs.Paper.S14.Die

/-! Algorithms 14.2–14.3, physical cost of the
announcement and the second phase. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {p n : ℕ}

/-- With a positive delay, every continuing
invocation leaves a positive timer, even after a zero
timer caused by damage. -/
theorem stays_positive (pos : 0 < p) {x y : Timer p} (e : next x = some y) :
    0 < y.wait.val := by
  unfold next at e
  split at e
  · contradiction
  obtain rfl := Option.some.inj e
  simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split
  · exact pos
  split
  · exact pos
  · simp only; omega

/-- After n uninterrupted calls from the default
state, while still live, the announcement is raised
exactly from the end of the first p calls. -/
theorem announced (pos : 0 < p) {y : Timer p} (h : iterateDie (fresh p) n = some y) :
    y.dying = true ↔ p ≤ n := by
  have rem : left y+n = 2*p ∧ 0 < y.wait.val := by
    induction n generalizing y with
    | zero =>
      have e : fresh p = y := Option.some.inj h
      subst y
      exact ⟨by simp [left,fresh,loaded,pos.ne',two_mul],pos⟩
    | succ m ih =>
      rw [iterateDie] at h
      cases z : iterateDie (fresh p) m with
      | none => simp [z] at h
      | some x =>
        simp only [z,Option.bind_some] at h
        have a := (ih z).1
        have b := drops x pos h
        exact ⟨by omega,stays_positive pos h⟩
  have f := y.wait.isLt
  have a := rem.2
  have u := rem.1
  cases e : y.dying <;> simp [left,a.ne',e] at u ⊢ <;> omega

/-- A clean announcement is visible for the full
second phase of p active invocations. -/
theorem visible (pos : 0 < p) (a : p ≤ n) (b : n < 2*p) :
    ∃ y, iterateDie (fresh p) n = some y ∧ y.dying = true := by
  cases e : iterateDie (fresh p) n with
  | none => exact False.elim (b.not_ge ((two_phases pos _).mp e))
  | some y => exact ⟨y,rfl,(announced pos e).mpr a⟩

variable {s : Level}

def purgeGuard (u : Ten.Input (Cell s)) (seen : Bool → Depth) (j : Bool) :=
  exposed u j ∧ ((seen (!j)).val ≤ delta ∨ u.center.kind ≠ .member ∨
    (u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))

def purge (u : Ten.Input (Cell s)) (seen : Bool → Depth) :=
  ∃ j, purgeGuard u seen j

def kill (x : Cell s) : Cell s := {x with kind := .latent}

def dieAction (x : Cell s) (w : Timer p) : Cell s × Option (Timer p) :=
  match next w with
  | none => (kill x,none)
  | some v => (x,some v)

/-- On the last action the cell becomes latent
without changing color. Otherwise the head is unchanged. -/
theorem effect (pos : 0 < p) (x : Cell s) (w : Timer p) :
    (dieAction x w).1 = (if left w = 1 then kill x else x) ∧
    (kill x).kind = .latent ∧ (kill x).color = x.color := by
  have f := (last w pos).1
  cases a : next w <;> simp [dieAction,a,← f,kill]

/-- Purge is called when either direction qualifies.
Both directions call the same death procedure. -/
theorem purge_choice (u : Ten.Input (Cell s)) (seen : Bool → Depth) :
    purge u seen ↔ purgeGuard u seen false ∨ purgeGuard u seen true := by
  simp only [purge,Bool.exists_bool]

/-- A fresh Purge invocation cannot kill before
264 consecutive active calls, and kills on call 264. -/
theorem purge_cost (n : ℕ) :
    iterateDie (fresh p₁) n = none ↔ 264 ≤ n := two_phases (by decide : 0 < p₁) n

/-- Even with corrupted initial timer state, 265
consecutive calls always suffice for Purge. -/
theorem purge_bound (x : Timer p₁) :
    iterateDie x 265 = none :=
  (service x (by decide) _).mpr (range x (by decide)).2

end
end Gacs.Paper.Fourteen
