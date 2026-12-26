module

public import Gacs.Paper.Frontier.ReceiptStatus

/-! §19.4. If a switch is still listening, unpack its exact previously observed offer. An unchanged stamp does not refresh the timer. -/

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
variable {s : Level} {d : Bool} {v : Ten.Input View}

theorem entered (pre : v.center.head.age < s.compute)
    (openAt : (snapshot s v).receiving = true) :
    v.center.old.latch.receiving = true ∧
      snapshot s v = normalize s ⟨true,fun d =>
        (v.center.old.latch.port d).accept v.center.head.age (offer s v d)⟩ := by
  rw [snapshot,flag] at openAt
  cases old : v.center.old.latch.receiving
  · simp [hear,old] at openAt
  refine ⟨rfl,?_⟩
  cases halt : Live.stop s .guarded v.center.head.age v.center.old.latch
  · simp [snapshot,hear,old,pre.not_ge,halt]
  simp [hear,old,pre.not_ge,halt] at openAt
  contradiction

def accepts (s : Level) (v : Ten.Input View) (d : Bool) :=
  (v.center.old.latch.port d).accept v.center.head.age (offer s v d)

theorem oldValid {z : Latch} (h : (Store.latch s).ok z) (d : Bool) :
    (Store.number s).ok (z.port d).atAge := by
  cases d
  · exact h.2.1.2.2.2.2
  exact h.2.2.2.2.2.2

theorem incomingStatus (pre : v.center.head.age < s.compute)
    (ok : (Store.latch s).ok v.center.old.latch)
    (openAt : (snapshot s v).receiving = true) (d : Bool) :
    let z := (snapshot s v).port d
    let q := accepts s v d
    z.age.isSome = q.age.isSome ∧ z.atAge = q.atAge ∧ z.adj = q.adj ∧ z.doomed = q.doomed := by
  obtain ⟨_,eq⟩ := entered pre openAt
  rw [eq]
  dsimp only
  rw [presence,storedTime,adjacency,death]
  refine ⟨rfl,storedAge ?_,rfl,rfl⟩
  dsimp only [Heard.accept]
  split
  · exact Store.holds s _ (by have := stages s;omega)
  exact oldValid ok d

def fresh (s : Level) (v : Ten.Input View) (d : Bool) :=
  (offer s v d).age.isSome = true ∧ (offer s v d).age ≠ (v.center.old.latch.port d).age

theorem distinct {x : ℕ} (posted : (offer s v d).age = some x)
    (other : (v.center.old.latch.port d).age ≠ some x) : fresh s v d :=
  ⟨by rw [posted];rfl,posted ▸ Ne.symm other⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

