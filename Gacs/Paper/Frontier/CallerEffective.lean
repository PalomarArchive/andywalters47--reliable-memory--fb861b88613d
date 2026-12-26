module

public import Gacs.Paper.Frontier.CallerOnSite

/-! §§19.7,19.11. Trace the two Hold rails together to the same last effective Process tally. Then trace its order tag to the earlier Compute broadcast, using physical read and write dates. Repeated calls and backward changes in age are admitted. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}

def saved (x : j.L.S) := (bank a.frame j.n x).votes.order
def announced (x : j.L.S) := (bank a.frame j.n x).votes.broadcast
/-- The word the closing call writes into the order register: the choice of the three banks. -/
def chosen (x : j.L.S) := Live.RoundCast.choose (bank a.frame j.n x).votes

variable (r : MemberRun j.A x u b) (safe : ∀ t ∈ Set.Icc u b, ageAt j x t < j.s.U-1)
include r

include safe
theorem tally (low : ageAt j x u + 1 < Live.Caller.due j.s)
    (high : Live.Caller.due j.s ≤ ageAt j x b) :
    ∃ q l, u < q ∧ l ≤ b ∧ PhysicalRead j.A x q l ∧ ageAt j x q + 1 = Live.Caller.due j.s ∧
      ageAt j x l = Live.Caller.due j.s ∧
      outcome (bank a.frame j.n (j.h x q)) = held a j (j.h x b) ∧
      held a j (j.h x l) = held a j (j.h x b) := by
  obtain ⟨q,l,p,f,c,h,i,z,k⟩ := sourceAt r safe (Live.Caller.due j.s) 1
    (held a j) (fun t => outcome (bank a.frame j.n (j.h x t))) (by
      intro g i on changed
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g r on changed
      refine ⟨w,act,eq,fun day => ?_⟩
      have live : (j.cell (j.h x (g.date i))).2.kind = .member :=
        r.live _ ⟨(g.point on.le).1,(g.point on.le).2.1⟩
      have cur : j.h x w = j.h x (g.date i) := eq
      have seen : ageAt j x w = ageAt j x (g.date i) := by unfold Stage.Ballot.ageAt;rw [cur]
      rw [←cur] at live
      exact selected a j (x:=j.h x w) (y:=j.h x (g.date (i+1))) ⟨_,rfl,act.called⟩
        (r.live _ ⟨(g.point on).1,(g.point on).2.1⟩) live day
        (seen.trans_lt (safe _ ⟨(g.point on.le).1,(g.point on.le).2.1⟩)))
      low (by omega)
  exact ⟨q,l,p,f,c,h,Nat.succ.inj i,z,k⟩


end
end Gacs.Paper.Frontier.Caller

