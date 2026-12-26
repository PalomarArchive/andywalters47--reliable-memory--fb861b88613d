module

public import Gacs.Paper.Frontier.CallerVote

/-! §19.7, physical base. Decode the old and new page from a legal bottom update, including the independent Rand bit. The artificial flag is necessarily clear at both sites of this one history column. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Seven (Det Rand attach)
abbrev Source (P : Tower) := Ten.Input (P.floor 0).S
abbrev TripleAt (P : Tower) := Strong.Triple (P.q+1)
def triple (P : Tower) (i : Source P) : TripleAt P := ((i.side false).1,i.center.1,(i.side true).1)

variable {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
include step

theorem oldTag : i.center.2 = false :=
  Bool.eq_false_iff.mpr step.1.1

theorem newTag : z.2 = false := congrArg Prod.snd step.2

theorem baseRow :
    let q := neighborhood P.low (triple P i)
    siteLetter P.low z.1 =
      ((Rand z.1,(Physical.switch P.jobs q).control),Physical.write P.program.rules P.jobs q) := by
  have eq := executed P.low (triple P i) P.program.rules P.jobs (Rand z.1)
  have d : Det z.1 = transition P.low P.program.rules P.jobs (triple P i) := congrArg Prod.fst step.2
  erw [← d,Seven.attach_back] at eq
  exact eq

theorem baseControl :
    (P.cell 0 z).2 = (Physical.switch P.jobs (neighborhood P.low (triple P i))).control := by
  rw [Tower.cell,newTag step]
  exact congrArg (fun b : Physical.Letter P.low => b.1.2) (baseRow step)

theorem baseVote : carried P 0 i.center z := by
  let q := neighborhood P.low (triple P i)
  have g : (Physical.switch P.jobs q).control.kind ≠ .vac := by
    rw [Physical.control,Control.put_kind]
    exact filled P.low _ _
  rw [carried,baseControl step,bank,Tower.cell,oldTag step]
  exact raw P.low _ P.jobs (Physical.config P.low P.jobs) (Physical.old q) g

theorem baseMemory :
    bank P 0 z = Physical.memory (Physical.write P.program.rules P.jobs
      (neighborhood P.low (triple P i))) := by
  rw [bank,newTag step,baseRow step]
  rfl


end
end Gacs.Paper.Frontier.Caller

