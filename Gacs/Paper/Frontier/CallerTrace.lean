module

public import Gacs.Paper.Frontier.CallerEffective
public import Gacs.Paper.Gap15.ClockVoteMajority

/-! §§19.7,19.11,20.2. At a terminal row reached on an ordinary column, the two stored Hold rails come from the same actual call. The command in force at that call was the earlier broadcast input to the terminal Compute read. -/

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

structure Origin (x : ℤ) (u b c d r t : Time) : Prop where
  began : u < c
  command : PhysicalRead j.A x c d
  old : ageAt j x c + 1 = j.s.process
  next : ageAt j x d = j.s.process
  order : d ≤ r
  installed : chosen a j (j.h x c) = saved a j (j.h x r)
  tally : PhysicalRead j.A x r t
  prior : ageAt j x r + 1 = Live.Caller.due j.s
  posted : ageAt j x t = Live.Caller.due j.s
  ends : t ≤ b
  value : outcome (bank a.frame j.n (j.h x r)) = held a j (j.h x b)
  stored : held a j (j.h x t) = held a j (j.h x b)

def passes (x : j.L.S) (bit : Bool) (r : Fin 3) :=
  (bank a.frame j.n x).narrow (Slot.box (Slot.vote r.val) bit)

def failure (x : ℤ) (c r : Time) (bit wanted : Bool) :=
  chosen a j (j.h x c) % 4 = 1 ∨
    ∃ i l : Fin 3, i ≠ l ∧ passes a j (j.h x r) bit i ≠ wanted ∧
      passes a j (j.h x r) bit l ≠ wanted

theorem conflict {c d r t : Time} (h : Origin a j x u b c d r t) {bit wanted : Bool}
    (wrong : held a j (j.h x b) bit ≠ wanted) : failure a j x c r bit wanted := by
  by_cases wipe : chosen a j (j.h x c) % 4 = 1
  · exact .inl wipe
  right
  rw [h.installed] at wipe
  change ¬(bank a.frame j.n (j.h x r)).votes.order % 4 = 1 at wipe
  let f := passes a j (j.h x r) bit
  have value : elect f = held a j (j.h x b) bit := by
    have l := congrFun h.value bit
    rw [Live.Caller.outcome,ite_eq_right wipe] at l
    exact l
  obtain ⟨i,_,v⟩ := Stage.Ballot.representative f 0
  obtain ⟨l,other,q⟩ := Stage.Ballot.representative f i
  exact ⟨l,i,other,fun e => wrong (value.symm.trans (q.symm.trans e)),
    fun e => wrong (value.symm.trans (v.symm.trans e))⟩


end
end Gacs.Paper.Frontier.Caller

