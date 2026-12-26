module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandFork

/-! §16.4 → §20.2. Specialize the four waiting obligations to the cases that survive the installed program. Other installations can use their original trace proof. No choice of an easier controller is available inside the named target. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


open Loading
open Stage.Pending

def named (D : Design) : Prop :=
  ∃ g K, ∃ a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128), D = a.design

def waiting (e : j.Pending) : Prop :=
  if named D then remainingWait e else e.traceWork

theorem filtered (e : j.Pending) (f : Gap15.funded j.s) (wide : Lift21.wideEnough ≤ j.s.plan.R)
    (h : e.traceWork) : waiting e := by
  rw [waiting]
  split
  next n =>
    obtain ⟨g,K,a,rfl⟩ := n
    exact casesLeft a j e f wide h
  exact h

theorem named_cases (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Pending) :
    waiting e ↔ remainingWait e := by
  have n : named (Assembly.receiver.design g) :=
    ⟨g,(2^46),Ribbon.receiver305 g,rfl⟩
  rw [waiting,ite_eq_left n]

end
end Gacs.Paper.Frontier.WorkBand
