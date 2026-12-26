module

public import Gacs.Paper.Frontier.ReceiptPurgeSafe
public import Gacs.Paper.Frontier.ReceiptReserveOffice

/-! §19.4. A genuinely safe age survives normalization in the real stored register. Each later safe offer replaces it or keeps it, including a repeated arrival with the identical age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

open Loading.Post

variable {s : Level} {α : ℕ}

theorem encodable {q : Option ℕ} (legal : Live.safe s q = true) :
    q.map (Post.rawAge s) = q := by
  cases q with
  | none => rfl
  | some n =>
    have safe : Live.margin s < n ∧ n + Live.margin s ≤ s.process := of_decide_eq_true legal
    rw [Option.map_some,Post.storedAge (Store.holds s n (by have := stages s;omega))]

theorem passes (p : Heard) (q : Offer) (n : ℕ)
    (ok : Live.safe s q.age = true)
    (valid : q.age = none → Live.safe s p.age = true) :
    Live.safe s (p.accept n q).age = true := by
  unfold Heard.accept
  dsimp only
  split
  · exact ok
  next old =>
    by_cases someAge : q.age = none
    · exact valid someAge
    have eq : q.age = p.age := by
      simp at old
      apply old
      cases e : q.age with
      | none => exact (someAge e).elim
      | some => rfl
    exact eq ▸ ok

theorem safeNext {z : Ten.Input View} (pre : z.center.head.age < s.compute)
    (ok : Live.safe s (Post.offer s z d).age = true)
    (valid : (Post.offer s z d).age = none →
      z.center.old.latch.receiving = true → Live.safe s (z.center.old.latch.port d).age = true) :
    (Post.snapshot s z).receiving = true →
      Live.safe s ((Post.snapshot s z).port d).age = true := by
  intro openAt
  obtain ⟨old,e⟩ := Post.entered pre openAt
  rw [e,Post.retainedAge]
  have hit := passes _ _ z.center.head.age ok (fun none => valid none old)
  exact (congrArg (Live.safe s) (encodable hit)).trans hit

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

