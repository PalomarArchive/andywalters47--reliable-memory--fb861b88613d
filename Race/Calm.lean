module

public import Race.Bits

/-! §§13.2, 14.3, 14.12. A germ falls only through its two-part timer, and the timer runs only on
calls which are charged. So a germ stands, undying, over any time in which no call on it is charged
and its age is not at the cut. With `bitHeld` this gives all of `Upright`. What is left to show for a
given history is that nothing charges the tip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t : Time} {r : Bool}

/-- One call which is not charged leaves a germ standing, with its timer reset. -/
theorem calmStep {i : Input (Control.S s)} {d : D s} (step : Follows i d)
    (old : i.center.2.kind = .germ) (calm : ¬charged i) (early : ¬atCut i) :
    d.kind = .germ ∧ d.death = Fourteen.fresh p₁ := by
  have timer : timerOut i = some (Fourteen.fresh p₁) := by rw [timerOut,ite_eq_right calm]
  have keep : change i = proceed i (Fourteen.fresh p₁) := by
    rw [change,ite_eq_right (by rw [old]; decide),ite_eq_right (by rw [old]; decide),living,timer]
    exact ite_eq_right fun e => early e.1
  have on : d.kind = .germ := by
    rw [step.kind,keep]
    exact old
  refine ⟨on,?_⟩
  obtain ⟨w,eq⟩ := step.on (on.trans_ne (by decide))
  rw [eq,put_death]
  change (change i).death = _
  rw [keep]; rfl

/-- A germ on which no call is charged stands, and is not dying. -/
theorem calmRun (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (first : (j.data y a).kind = .germ) (clean : (j.data y a).death.dying = false)
    (calm : ∀ t, a ≤ t+j.s.high → t ≤ b →
      ¬charged (j.inputAt y t) ∧ ¬atCut (j.inputAt y t)) :
    ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ ∧ (j.data y t).death.dying = false := by
  intro t ht
  let P (_ : ℕ) (d : D j.s) := d.kind = .germ ∧ d.death.dying = false
  have run : j.fundedAt y a t P := by
    apply Stage.pay_calls_from P ht.1 _ ⟨first,clean⟩
      (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u before lag _ step _ n _ h
      obtain ⟨free,early⟩ := calm u (newer.le.trans lag.le) (before.le.trans (prior.trans ht.2))
      obtain ⟨on,timer⟩ := calmStep step h.1 free early
      exact ⟨on,by rw [timer]; rfl⟩
    · exact fun _ _ k => dayGuard loc safe (k.trans (ht.2.trans cap))
  obtain ⟨_,_,h,_⟩ := run
  exact h

/-- The whole of `Upright` for a cell off the center, from calm calls and the bit of its inner neighbour. -/
theorem upright_of_calm (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (first : raisedBit (j.data y a)) (clean : (j.data y a).death.dying = false)
    (calm : ∀ t, a ≤ t+j.s.high → t ≤ b →
      ¬charged (j.inputAt y t) ∧ ¬atCut (j.inputAt y t))
    (out : ∀ t ∈ Set.Icc a b, beyond (j.data y t) r)
    (inside : ∀ t, a ≤ t+j.s.high → t ≤ b → raisedBit (j.data (donor j y r) t)) :
    Upright j y a b := by
  have stand := calmRun loc safe cap first.1 clean calm
  have bits := bitHeld loc safe early cap (fun t h => (stand t h).1) out first.2 inside
  exact ⟨fun t h => (stand t h).1,fun t h => (bits t h).2,fun t h => (stand t h).2⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.calmRun
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.upright_of_calm
