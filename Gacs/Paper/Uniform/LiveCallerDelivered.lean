module

public import Gacs.Paper.Uniform.LiveCallerDispatch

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

theorem finished (e : PaidFor s) (ok : Height.Scale s.plan r) (pos : j < s.Q)
    (late : starts s l + fee s ≤ n) :
    driver (job s j n) (Live.low (target l)) .keep := by
  cases l with
  | some l =>
    have addr : Desk.Wave.inside s (↑j) := ⟨by omega,by omega⟩
    exact Last.spare (by fin_cases l <;> decide) (.inl (by fin_cases l <;> decide))
      (Recover.Receiver.computeScope ⟨s,j,305⟩ (clock s n))
      (Scalar.safeCompute ⟨s,j,305⟩ l addr ok n late)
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

theorem spare (l : Option (Fin 3)) :
    Live.low (target l) < Slot.boxes ∧ sharedSlot (Live.low (target l)) = false := by
  cases l with
  | some l => fin_cases l <;> decide
  | none => decide

theorem computes (q : Ten.Input View) (aux : ℕ)
    (member : q.center.head.member = true) (addr : q.center.head.addr = ↑j)
    (day : q.center.head.age = n) (hi : n < s.process) :
    selected s ⟨.guarded,305,aux⟩ q = job s j n := by
  rw [selected,Visit.issue,ite_eq_right (fun h => hi.not_ge (day ▸ h.1)),ite_eq_left member]
  simp only [day,addr];rfl

theorem delivered (e : PaidFor s) (ok : Height.Scale s.plan r) (pos : j < s.Q)
    (q : Ten.Input View) (aux : ℕ) (adv : Bool)
    (member : q.center.head.member = true) (addr : q.center.head.addr = ↑j)
    (day : q.center.head.age = n) (hi : n < s.process) (after : pulseAt s l ≤ n) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false adv).mail.narrow (Live.low (target l)) =
      if n = pulseAt s l then q.center.old.narrow Header.prepared
      else q.center.old.narrow (Live.low (target l)) := by
  have g := computes q aux member addr day hi
  obtain ⟨bound,free⟩ := spare l
  split
  next h =>
    exact Last.call _ _ _ _ _ (Last.early _ _ (by rw [day]; exact hi)) bound free (Local.copy (j:=Header.prepared) (by decide))
      (by rw [g,h]; exact fires l j e) (.inr (by
        have b := (times l e).1; have c := (times l e).2.1; rw [day]; omega))
  next h =>
    refine Last.call _ _ _ _ _ (Last.early _ _ (by rw [day]; exact hi)) bound free Local.keep ?_ (.inr (by
        have b := (times l e).1; have c := (times l e).2.1; rw [day]; omega))
    rw [g]
    by_cases c : n < starts s l + fee s
    · exact later e ok pos (by omega) c
    exact finished e ok pos (by omega)

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

