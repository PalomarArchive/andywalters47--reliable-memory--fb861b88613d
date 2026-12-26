module

public import Gacs.Paper.Frontier.CurtainBoth

/-! §19.7. The literal program writes the prepared bit at one address-local age and preserves that bit throughout all later Compute calls, including the final Hold vote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun Twenty Live.Desk
open Last
namespace Ballots
variable {u j t r n : ℕ} {l : Option (Fin 3)}

variable (b : Bool)

theorem bothFinished (e : PaidFor s) (ok : Height.Scale s.plan r) (pos : j < s.Q)
    (late : starts s l + fee s ≤ n) :
    driver (job s j n) (Slot.box (target l) b) .keep := by
  cases l with
  | some l =>
    have addr : Desk.Wave.inside s (↑j) := ⟨by omega,by omega⟩
    exact Last.spare (by fin_cases l <;> cases b <;> decide) (.inl (by fin_cases l <;> cases b <;> decide))
      (Recover.Receiver.computeScope ⟨s,j,305⟩ (clock s n))
      (Scalar.Both.safeCompute b ⟨s,j,305⟩ l addr ok n late)
  | none =>
    change Draw.endAge (Recover.Receiver.plan 305) s ≤ n at late
    have d := Wave.date_count s j n
    have a := Draw.remaining (t := Wave.date s j n) (i:=j) e (by
      rw [d]; unfold Draw.endAge at late;omega)
    dsimp only at a
    rw [d,ite_eq_right late.not_gt] at a
    change (job s j n).pending = none at a
    simp only [driver,Last.draw,a]
    exact ⟨rfl,rfl⟩

theorem bothSpare (l : Option (Fin 3)) :
    Slot.box (target l) b < Slot.boxes ∧ sharedSlot (Slot.box (target l) b) = false := by
  cases l with
  | some l => fin_cases l <;> cases b <;> decide
  | none => cases b <;> decide

theorem keepBoth (e : PaidFor s) (ok : Height.Scale s.plan r) (pos : j < s.Q)
    (q : Ten.Input View) (aux : ℕ) (adv : Bool)
    (member : q.center.head.member = true) (addr : q.center.head.addr = ↑j)
    (day : q.center.head.age = n) (hi : n < s.process) (after : starts s l + fee s ≤ n) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false adv).mail.narrow
      (Slot.box (target l) b) = q.center.old.narrow (Slot.box (target l) b) := by
  have g := computes q aux member addr day hi
  obtain ⟨bound,free⟩ := bothSpare b l
  refine Last.call _ _ _ _ _ (Last.early _ _ (by rw [day]; exact hi)) bound free Local.keep ?_
    (.inr (by have b := (times l e).1; rw [day]; omega))
  rw [g]
  exact bothFinished b e ok pos after

end Ballots
end
end Gacs.Paper.Uniform.Live.Caller

