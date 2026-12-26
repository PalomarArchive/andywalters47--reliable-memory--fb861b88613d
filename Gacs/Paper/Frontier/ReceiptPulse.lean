module

public import Gacs.Paper.Frontier.ReceiptOpen

/-! §19.4. A real change of peer age renews the latch even if the address label is unchanged. A silent offer does not. Bounds use the actual local age of the observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
variable {s : Level} {n : ℕ} {d adj : Bool} {v : Ten.Input View}

def pulse (s : Level) (n : ℕ) (d adj : Bool) (v : Ten.Input View) :=
  fresh s v d ∧ n < v.center.head.age + Live.quiet s ∧
    (offer s v d).adj = adj ∧ (offer s v d).doomed = some false

def compatible (s : Level) (n : ℕ) (d adj : Bool) (v : Ten.Input View) :=
  ((offer s v d).age.isSome = true → (offer s v d).adj = adj) ∧
    (offer s v d).doomed ≠ some true ∧
    (fresh s v d → n < v.center.head.age + Live.quiet s)

def expired (s : Level) (n : ℕ) (d : Bool) (v : Ten.Input View) :=
  (offer s v d).age.isSome = true → v.center.head.age + Live.quiet s ≤ n

variable (pre : v.center.head.age < s.compute) (ok : (Store.latch s).ok v.center.old.latch)
include pre ok

theorem replenish (sig : pulse s n d adj v) : activeAt s n d adj (snapshot s v) := by
  intro openAt
  obtain ⟨a,t,c,e⟩ := incomingStatus pre ok openAt d
  obtain ⟨⟨yes,new⟩,warm,contact,undoomed⟩ := sig
  rw [a,t,c,e]
  simp [accepts,Heard.accept,yes,new,warm,contact,undoomed]

theorem follow (old : activeAt s n d adj v.center.old.latch)
    (sig : compatible s n d adj v) : activeAt s n d adj (snapshot s v) := by
  intro openAt
  obtain ⟨a,t,c,e⟩ := incomingStatus pre ok openAt d
  obtain ⟨present,warm,contact,safe⟩ := old (entered pre openAt).1
  have death : ((offer s v d).doomed.getD (v.center.old.latch.port d).doomed) = false := by
    cases x : (offer s v d).doomed with
    | none => exact safe
    | some b =>
      cases b
      · rfl
      exact (sig.2.1 x).elim
  rw [a,t,c,e]
  cases yes : (offer s v d).age.isSome
  · simp [accepts,Heard.accept,yes,present,warm,contact,death]
  by_cases new : (offer s v d).age = (v.center.old.latch.port d).age
  · have stable := sig.1 yes
    simp [accepts,Heard.accept,present,warm,stable,death,new]
  have date := sig.2.2 ⟨yes,new⟩
  simp [accepts,Heard.accept,yes,new,date,sig.1 yes,death]

theorem fading (old : absentAt s n d v.center.old.latch)
    (sig : expired s n d v) : absentAt s n d (snapshot s v) := by
  intro openAt
  obtain ⟨a,t,c,_⟩ := incomingStatus pre ok openAt d
  have start := old (entered pre openAt).1
  rw [a,t,c]
  cases yes : (offer s v d).age.isSome
  · simpa [accepts,Heard.accept,yes] using start
  by_cases new : (offer s v d).age = (v.center.old.latch.port d).age
  · have exists' : (v.center.old.latch.port d).age.isSome = true := new ▸ yes
    have prev := start.resolve_right (fun x => Bool.false_ne_true (x.1.symm.trans exists'))
    simp [accepts,Heard.accept,new,prev]
  simp [accepts,Heard.accept,yes,new,sig yes]

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

