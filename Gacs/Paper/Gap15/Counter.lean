module

public import Gacs.Paper.Gap15.Walk

/-! G → 15.12(2), 15.16. Price an opposing Grow.passive step from a newly loaded countdown, leaving the first arrival free. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

/-- The passive clock charges a fresh recipient. Its guard can
toggle arbitrarily, including missed calls and inactive periods. -/
structure Wait (A : Scene s S D) (a b : Time) where
  x : ℤ
  t : ℕ → Time
  ticks : ℕ
  active : ℕ → Bool
  wait : ℕ → Counter growDelay
  fresh : wait 0 = loaded growDelay
  step : ∀ i < ticks, wait (i+1) = (waitStep (active i) (wait i)).2
  fired : (waitStep (active ticks) (wait ticks)).1 = true
  start : a ≤ t 0
  finish : t ticks ≤ b
  period : A.M.P.lower = s.low
  passed : Fourteen.passed A.M A.h
  seen : ∀ i < ticks, switch A.h x (t i) ∧ Seven.nextSwitch A.h x (t i) (t (i+1)) ∧
    A.M.L.present (A.h x (t i)) ∧ Fourteen.guard A.M A.h x (t (i+1)) false

namespace Wait
variable {a b : Time} (w : Wait A a b)

/-- Each successful decrement consumes a call. A reload never
helps finish an interval that began with a full counter. -/
theorem full : growDelay ≤ w.ticks+1 := by
  have f : ∀ i ≤ w.ticks, growDelay ≤ i+(w.wait i).val := by
    intro i
    induction i with
    | zero => exact fun _ => by simp [w.fresh,loaded]
    | succ i ih =>
      intro l
      have d := ih (by omega)
      rw [w.step i l]
      unfold waitStep
      split_ifs <;> simp only [loaded] <;> omega
  have g := f _ le_rfl
  have h := w.fired
  cases e : w.active w.ticks with
  | false => rw [e,cancel] at h; contradiction
  | true =>
    rw [e,fires] at h
    omega

/-- The actual protected dwell tests force the lower spacing.
The first read may coincide with the donor's arrival. -/
theorem spaced (i : ℕ) (l : i ≤ w.ticks) : a+(i:Time)*s.low ≤ w.t i := by
  induction i with
  | zero => simpa using w.start
  | succ i ih =>
    obtain ⟨v,e,p,g⟩ := w.seen i l
    have f := Fourteen.lower w.passed v e p g
    rw [w.period] at f
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left (ih (by omega)) _).trans f

include w in
/-- Each further growth step takes at least p₃′−1 lower
dwells. No simultaneous first-call charge is assumed. -/
theorem length : a+(growDelay-1:ℕ)*s.low ≤ b := by
  have r : growDelay-1 ≤ w.ticks := Nat.sub_le_iff_le_add.mpr w.full
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) zero_le) _).trans
    ((w.spaced _ le_rfl).trans w.finish)

end Wait

end
end Gacs.Paper.Gap15
