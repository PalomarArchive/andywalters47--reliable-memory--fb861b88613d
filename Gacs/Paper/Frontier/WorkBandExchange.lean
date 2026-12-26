module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandNoReplay

/-! §§19–20. Both exits of a covered task on the installed program. The five direct predicates and physical restart or vacancy hold on one execution. No common neighborhood claim for this direct guard. -/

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

namespace Cycle
variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)
   (b : Stretch j e.x lo hi pivot) {arg : Ten.Input j.U.S}

variable (init : j.startBirth) (date : e.u ∈ Set.Icc lo hi)
    (data : Two j e.x lo hi arg) (clean : j.proper arg)
    (home : arg.center = fromRow j.r j.h e.x e.u)
    (paid : lo + (lead j.s:Time)*j.s.high ≤ hi)
    (dry : j.clearBand e.x lo e.v)
variable (last : hi ≤ e.v) (clear : e.clearWork)
include b init date data clean home paid dry last

def Wired (out : j.Output) (arg : Ten.Input j.U.S) :=
  out.input = arg ∧ Five Assembly.receiver goal e out ∧
    (out.output = j.U.L.vacancy.vac ∨
      Ribbon.encoded (p:=(Ribbon.receiver305 goal).frame) (n:=j.n)
        (Ribbon.receiver305 goal).scale (block j.s j.L j.h e.x e.v) out.output)

include clear in
theorem exchange : ∃ out, Wired goal e out arg := by
  by_cases gone : (j.U.Tr arg).1.kind = .vac
  · obtain ⟨out,equal,blank,proof⟩ := vacated goal e b init date data clean gone last paid (j.outer_rim dry)
    exact ⟨out,equal,proof,.inl blank⟩
  have up : j.undoomed e.x hi := fun _ on =>
    (gate_home goal e b data clean home on).trans (decide_eq_false gone)
  have stop := onTime goal e b date data clean home paid dry gone
  have clip : Caller.Clip j e.x lo hi e.v pivot :=
    ⟨Assembly.receiver.room goal,b.strip,paid,b.late,up,last,.inl stop,j.outer_rim dry,untilEnd b dry⟩
  have cap := terminal j e (Assembly.receiver.room goal) init clear (clip.alive e.v ⟨last,le_rfl⟩).1
  obtain ⟨out,same,_,proof,encoded⟩ :=
    five goal e b init date data clean gone ⟨paid,last,.inl stop,j.outer_rim dry,clip.safe,cap⟩ home
  exact ⟨out,same,proof,.inr encoded⟩

include clear in
theorem loop (wide : neighborhoodAt goal e arg) :
    ∃ out, Run Assembly.receiver goal e out ∧ Wired goal e out arg := by
  obtain ⟨out,w⟩ := exchange goal e b init date data clean home paid dry last clear
  rw [←w.1] at home clean wide
  exact ⟨out,composed Assembly.receiver goal e out init home clean.1 w.2.1 wide,w⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
