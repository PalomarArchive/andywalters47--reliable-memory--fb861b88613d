module

public import Race.Weak

/-! §§14.12, 14.16. The bit of an arm. A germ off the center copies the bit of its neighbour
toward the center. So while the home's inner cell keeps its bit up, so does the next one, and
the tip of a run needs no premise about its bit beyond the first cell. -/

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a b t u v : Time}
  {r : Bool} {L m : ℕ}

/-- A germ which shows its bit up. -/
def raisedBit (d : D (p.lev n)) : Prop := d.kind = .germ ∧ d.core.val.dominant = true

/-- The cell y lies outside its neighbour on side r, which is toward the center. -/
def beyond (d : D (p.lev n)) (r : Bool) : Prop :=
  d.core.val.addr.val ≠ center (p.lev n) ∧ decide (d.core.val.addr.val < center (p.lev n)) = r

/-- The bit of y stays up while its inner neighbour shows a bit, from one period before. -/
theorem bitHeld (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (on : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ)
    (out : ∀ t ∈ Set.Icc a b, beyond (j.data y t) r)
    (first : (j.data y a).core.val.dominant = true)
    (inside : ∀ t, a ≤ t+j.s.high → t ≤ b → raisedBit (j.data (donor j y r) t)) :
    ∀ t ∈ Set.Icc a b, raisedBit (j.data y t) := by
  intro t ht
  let P (_ : ℕ) (d : D j.s) := raisedBit d ∧ beyond d r
  have run : j.fundedAt y a t P := by
    apply Stage.pay_calls_from P ht.1 _ ⟨⟨on a ⟨le_rfl,early⟩,first⟩,out a ⟨le_rfl,early⟩⟩
      (fun _ _ h => h.1.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u before lag _ step _ n _ h
      have hw : w ∈ Set.Icc a b := ⟨newer.le,prior.trans ht.2⟩
      have old : (j.data y u).kind = .germ := h.1.1
      have here : j.present y u := (p.present _ _).mpr (old.trans_ne (by decide : Kind.germ ≠ .vac))
      have near := inside u (newer.le.trans lag.le) (before.le.trans hw.2)
      obtain ⟨side,_⟩ := livePort_raw loc safe (before.le.trans (hw.2.trans cap))
        (show (j.data (donor j y r) u).kind.live by rw [near.1]; decide) here
      refine ⟨⟨on w hw,?_⟩,out w hw⟩
      rw [(readout step old (on w hw)).2.2.2]
      unfold dominantStep
      dsimp only
      rw [ite_eq_right (not_not.mpr (show (j.inputAt y u).center.2.sprout.kind = .germ from old)),
        ite_eq_right (show ¬(j.inputAt y u).center.2.sprout.addr.val = center j.s from h.2.1),
        show decide ((j.inputAt y u).center.2.sprout.addr.val < center j.s) = r from h.2.2]
      split
      · change ((sight j y u).side r).2.core.val.dominant = true
        rw [side]; exact near.2
      · exact h.1.2
    · exact fun _ _ k => dayGuard loc safe (k.trans (ht.2.trans cap))
  obtain ⟨_,_,h,_⟩ := run
  exact h.1

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.bitHeld
