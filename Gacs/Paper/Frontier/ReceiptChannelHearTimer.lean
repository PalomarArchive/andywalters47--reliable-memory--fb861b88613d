module

public import Gacs.Paper.Frontier.ReceiptChannelHearReport

/-! §19.4. An explicitly nonadjacent report resets the stored Adj to false. Distinct ages establish a valid lease even when the first age repeats an old one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {d : Bool} {n : ℕ}
variable {s : Level} {v : Ten.Input View} {α β : ℕ}

def Listening (s : Level) (n : ℕ) (d : Bool) (exception : Option ℕ) (z : Latch) :=
  z.receiving = true →
    (z.port d).age.isSome = true ∧ (z.port d).adj = false ∧
      (n < (z.port d).atAge + Live.quiet s ∨ (z.port d).age = exception)

variable (pre : v.center.head.age < s.compute) (ok : (Store.latch s).ok v.center.old.latch)
include pre ok

theorem beginning (hit : (offer s v d).age = some α)
    (small : α ≤ s.process) (touch : (offer s v d).adj = false) :
    Listening s n d (some α) (snapshot s v) := by
  intro openAt
  obtain ⟨seen,_,link,_⟩ := incomingStatus pre ok openAt d
  rw [seen,link]
  have eq : (Post.accepts s v d).age = some α ∧ (Post.accepts s v d).adj = false := by
    unfold Post.accepts Heard.accept
    rw [hit,touch]
    simp only [Option.isSome_some,ite_true,Bool.true_and,bne_iff_ne]
    split <;> grind
  refine ⟨by rw [eq.1];rfl,eq.2,.inr ?_⟩
  rw [(entered pre openAt).2,retainedAge]
  change (Post.accepts s v d).age.map (rawAge s) = some α
  rw [eq.1,Option.map_some,storedAge (Store.holds s α (by have := stages s; omega))]

theorem maintain {exception : Option ℕ} (old : Listening s n d exception v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s)
    (touch : (offer s v d).age.isSome = true → (offer s v d).adj = false)
    (small : ∀ x, exception = some x → x ≤ s.process) :
    Listening s n d exception (snapshot s v) := by
  intro openAt
  obtain ⟨seen,atAge,link,_⟩ := incomingStatus pre ok openAt d
  obtain ⟨was,met,paid⟩ := old (entered pre openAt).1
  rw [seen,atAge,link]
  have adm : (Post.accepts s v d).adj = false := by
    cases yes : (offer s v d).age.isSome <;> simp [Post.accepts,Heard.accept,yes,met,touch]
  refine ⟨?_,adm,?_⟩
  · simp only [Post.accepts,Heard.accept]
    split
    · rename_i h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    exact was
  by_cases h : (offer s v d).age.isSome && (offer s v d).age != (v.center.old.latch.port d).age
  · exact .inl (by simp only [Post.accepts,Heard.accept,h,ite_true]; exact recent)
  have eq : (Post.accepts s v d).age = (v.center.old.latch.port d).age ∧
      (Post.accepts s v d).atAge = (v.center.old.latch.port d).atAge := by
    simp [Post.accepts,Heard.accept,h]
  rcases paid with paid|same
  · exact .inl (by rwa [eq.2])
  right
  rw [(entered pre openAt).2,retainedAge]
  change (Post.accepts s v d).age.map (rawAge s) = exception
  rw [eq.1,same]
  cases e : exception with
  | none => rfl
  | some x =>
    have := small x e
    rw [Option.map_some,storedAge (Store.holds s x (by have := stages s; omega))]

theorem renew (old : Listening s n d (some α) v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s)
    (hit : (offer s v d).age = some β) (other : β ≠ α) (touch : (offer s v d).adj = false) :
    Listening s n d none (snapshot s v) := by
  intro openAt
  obtain ⟨seen,atAge,link,_⟩ := incomingStatus pre ok openAt d
  obtain ⟨was,_,paid⟩ := old (entered pre openAt).1
  rw [seen,atAge,link]
  by_cases e : (v.center.old.latch.port d).age = some β
  · have h := paid.resolve_right (by rw [e]; exact mt Option.some.inj other)
    simp [Post.accepts,Heard.accept,hit,e,touch,h]
  simp [Post.accepts,Heard.accept,hit,touch,Ne.symm e,recent]


end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
