module

public import Gacs.Paper.Uniform.LiveCallerReading

/-! §19.7. The final Compute call forms the three-candidate majority for arbitrary upper utility width. By this call even the third encoder has stopped. -/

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

theorem closing {q : Ten.Input View} (e : PaidFor s) (aux : ℕ)
    (member : q.center.head.member = true) (stop : q.center.head.age+1 = s.process) :
    selected s ⟨.guarded,305,aux⟩ q = blank := by
  rw [selected,Visit.issue,ite_eq_right (fun h =>
    (show q.center.head.age < s.process by omega).not_ge h.1),ite_eq_left member]
  exact finalBlank ⟨s,q.center.head.addr,305⟩ e _ stop

theorem elected (e : PaidFor s) (q : Ten.Input View) (aux : ℕ) (adv : Bool) {same : Bool}
    (member : q.center.head.member = true) (stop : q.center.head.age+1 = s.process) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false adv same).mail.narrow 8 =
      Live.majority (q.center.old.narrow 10) (q.center.old.narrow 12) (q.center.old.narrow 14) := by
  apply Eq.trans _ (selectHold adv 305 member stop e)
  have h := closing e aux member stop
  have z := closing e (Access.utility s.next) member stop
  unfold selected at h z
  have young : q.center.head.age < s.process := by omega
  have late : s.compute ≤ q.center.head.age := by have := stages s; omega
  rw [Deck23.issue_late s _ _ q false adv _ late,Deck23.issue_late s _ _ q false adv _ late]
  simp only [rawIssue,h,z,Protection.before young]
  rfl

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

