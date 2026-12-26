module

public import Gacs.Paper.Frontier.ReceiptHistory

/-! §19.4. Two different valid ages refresh an open latch even with arbitrary previous age. Until the second report, a nonrenewed timer can only accompany the first report itself. -/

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
variable {s : Level} {v : Ten.Input View} {α β : ℕ}

def Current (s : Level) (n : ℕ) (d : Bool) (exception : Option ℕ) (z : Latch) :=
  z.receiving = true →
    (z.port d).age.isSome = true ∧ (z.port d).adj = true ∧
      (n < (z.port d).atAge + Live.quiet s ∨ (z.port d).age = exception)

variable (pre : v.center.head.age < s.compute) (ok : (Store.latch s).ok v.center.old.latch)
include pre ok

theorem firstReport (hit : (offer s v d).age = some α)
    (small : α ≤ s.process) (touch : (offer s v d).adj = true) :
    Current s n d (some α) (snapshot s v) := by
  intro openAt
  obtain ⟨seen,_,link,_⟩ := incomingStatus pre ok openAt d
  rw [seen,link]
  have eq : (Post.accepts s v d).age = some α ∧ (Post.accepts s v d).adj = true := by
    unfold Post.accepts Heard.accept
    rw [hit,touch]
    simp only [Option.isSome_some,ite_true,Bool.true_and,bne_iff_ne]
    split <;> grind
  refine ⟨by rw [eq.1];rfl,eq.2,.inr ?_⟩
  rw [(entered pre openAt).2,retainedAge]
  change (Post.accepts s v d).age.map (rawAge s) = some α
  rw [eq.1,Option.map_some,storedAge (Store.holds s α (by have := stages s; omega))]

theorem onward {exception : Option ℕ} (old : Current s n d exception v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s)
    (touch : (offer s v d).age.isSome = true → (offer s v d).adj = true)
    (small : ∀ x, exception = some x → x ≤ s.process) :
    Current s n d exception (snapshot s v) := by
  intro openAt
  obtain ⟨seen,atAge,link,_⟩ := incomingStatus pre ok openAt d
  obtain ⟨was,met,paid⟩ := old (entered pre openAt).1
  rw [seen,atAge,link]
  have adm : (Post.accepts s v d).adj = true := by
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

theorem secondReport (old : Current s n d (some α) v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s)
    (hit : (offer s v d).age = some β) (other : β ≠ α) (touch : (offer s v d).adj = true) :
    Current s n d none (snapshot s v) := by
  intro openAt
  obtain ⟨seen,atAge,link,_⟩ := incomingStatus pre ok openAt d
  obtain ⟨was,_,paid⟩ := old (entered pre openAt).1
  rw [seen,atAge,link]
  by_cases e : (v.center.old.latch.port d).age = some β
  · have h := paid.resolve_right (by rw [e]; exact mt Option.some.inj other)
    simp [Post.accepts,Heard.accept,hit,e,touch,h]
  simp [Post.accepts,Heard.accept,hit,touch,Ne.symm e,recent]

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

