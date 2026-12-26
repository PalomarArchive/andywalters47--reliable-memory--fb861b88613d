module

public import Gacs.Paper.Frontier.CallerTrace
public import Gacs.Paper.Frontier.CallerEffectiveOld

/-! The part of CallerTrace that was proved through the order and vote-bank laws of the former writer. Statements and names are unchanged. -/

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

theorem origin (r : MemberRun j.A x u b) (safe : ∀ t ∈ Set.Icc u b, ageAt j x t < j.s.U-1)
    (lo : ageAt j x u + 1 < j.s.process) (hi : Live.Caller.due j.s ≤ ageAt j x b) :
    ∃ c d r t, Origin a j x u b c d r t := by
  have date := dueDate a j
  have q := (stages j.s).1
  obtain ⟨v,w,f,l,act,pre,post,seen,stored⟩ := tally a j r safe (by omega) hi
  have end' := act.before.le.trans l
  have run : MemberRun j.A x u v := ⟨j.ground,f.le,
    fun y h => r.live y ⟨h.1,h.2.trans end'⟩,fun y h => r.tests y ⟨h.1,h.2.trans end'⟩⟩
  obtain ⟨c,d,start,e,call,old,next,used,_⟩ :=
    command a j run lo (by omega) (fun y h => safe _ ⟨h.1,h.2.trans end'⟩)
  exact ⟨c,d,v,w,start,call,old,next,e,used,act,pre,post,l,seen,stored⟩

end
end Gacs.Paper.Frontier.Caller

