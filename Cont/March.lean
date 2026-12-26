module

public import Cont.Body

/-! The speed limit of a marching cell which is not a member: one age costs a whole count of 132 calls. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- 132 for each age and one for each call already waited. -/
def tread {s : Level} (z : Control.D s) : ℕ := 132*z.repair.age.val+(133-marchLeft z.marchWait)

theorem tread_low {s : Level} (z : Control.D s) : 132*z.repair.age.val ≤ tread z := by unfold tread; omega
theorem tread_high {s : Level} (z : Control.D s) : tread z ≤ 132*z.repair.age.val+132 := by
  have := (march_range z.marchWait).1
  unfold tread; omega

variable {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s}

/-- Another kind which goes on keeps its counter by the clock of March. -/
theorem arm_count (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member) :
    d.marchWait = marchClock w := by
  have no := (arm_motion call old live out).1
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [put_march]
  have c : (change w).kind.live := by
    have := call.kind
    rwa [this] at live
  have go : Control.continuing w (change w) := ⟨old,c⟩
  change (if Control.continuing w (change w) then if ending w then loaded p₁ else marchClock w else _) = _
  rw [ite_eq_left go,ite_eq_right no]

/-- One call adds at most one. -/
theorem tread_step (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member) :
    tread d ≤ tread w.center.2+1 := by
  have age := (arm_motion call old live out).2.2.2
  have count := arm_count call old live out
  have spent : w.center.2.marchWait.val ≤ d.marchWait.val+1 := by rw [count]; exact march_spent w
  have r := march_range w.center.2.marchWait
  have r' := march_range d.marchWait
  have eq : w.center.2.repair.age = (cells w).center.age := rfl
  have p : p₁ = 132 := rfl
  by_cases same : (movement w).1.age = (cells w).center.age
  · have : d.repair.age.val = w.center.2.repair.age.val := by rw [←age,same,eq]
    unfold tread
    rw [this]
    have : marchLeft w.center.2.marchWait ≤ marchLeft d.marchWait+1 := by
      by_cases z : w.center.2.marchWait.val = 0
      · have full : marchClock w = loaded p₁ ∨ marchClock w = w.center.2.marchWait := by
          unfold marchClock movement marchStep waitStep
          simp only [z]
          split_ifs <;> simp_all
        rw [←count] at full
        rcases full with h|h
        · rw [h]; unfold marchLeft loaded; simp [z,p]
        · rw [h]; omega
      · unfold marchLeft at *
        rw [ite_eq_right z] at *
        split <;> omega
    omega
  · have fire : (waitStep true w.center.2.marchWait).1 = true ∧ mayMarch (cells w) := by
      by_contra q
      apply same
      unfold movement marchStep
      dsimp only
      rw [ite_eq_right q]
    have one : w.center.2.marchWait.val = 1 := by
      have := fire.1
      simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq] at this
      split_ifs at this
      assumption
    have full := march_fires w one fire.2
    rw [←count] at full
    have up : d.repair.age.val ≤ w.center.2.repair.age.val+1 := by
      rw [←age]
      have := fire.2
      unfold movement marchStep
      dsimp only
      rw [ite_eq_left fire]
      exact (plus_age this.2.1).1.le
    unfold tread
    rw [full]
    have a : marchLeft (loaded p₁) = 132 := by decide
    have b : marchLeft w.center.2.marchWait = 1 := by unfold marchLeft; rw [one]; rfl
    rw [a,b]
    omega

end
end Gacs.Paper.SteadyBirth
