module

public import Gacs.Paper.Frontier.CallerEffective

/-! The closing call of CallerEffective. `command` now names the word the machine writes, `chosen`, the choice of the three banks, where it named the second bank alone. -/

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

variable (r : MemberRun j.A x u b) (safe : ∀ t ∈ Set.Icc u b, ageAt j x t < j.s.U-1)
include r

theorem command (low : ageAt j x u + 1 < j.s.process)
    (high : j.s.process ≤ ageAt j x b)
    (guard : ∀ t ∈ Set.Icc u b, ageAt j x t < j.s.U-1) :
    ∃ q l, u < q ∧ l ≤ b ∧ PhysicalRead j.A x q l ∧ ageAt j x q + 1 = j.s.process ∧
      ageAt j x l = j.s.process ∧ chosen a j (j.h x q) = saved a j (j.h x b) ∧
      saved a j (j.h x l) = saved a j (j.h x b) := by
  obtain ⟨q,l,p,f,c,h,i,z,k⟩ := sourceAt r guard j.s.process 1
    (saved a j) (fun t => chosen a j (j.h x t)) (by
      intro g i on changed
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g r on changed
      refine ⟨w,act,eq,fun late => ?_⟩
      have live : (j.cell (j.h x (g.date (i+1)))).2.kind = .member :=
        r.live _ ⟨(g.point on).1,(g.point on).2.1⟩
      have ap := applies a j (x:=j.h x w) ⟨_,rfl,act.called⟩ live
      by_cases last : ageAt j x w + 1 = j.s.process
      · exact (ap.close last).trans (ite_eq_left last).symm
      · have past : j.s.process ≤ ageAt j x w := by omega
        exact (ap.order (settled past)).trans
          ((ite_eq_right last).trans (ite_eq_right last).symm))
      low (by omega)
  exact ⟨q,l,p,f,c,h,Nat.succ.inj i,z,k⟩

include safe
end
end Gacs.Paper.Frontier.Caller

