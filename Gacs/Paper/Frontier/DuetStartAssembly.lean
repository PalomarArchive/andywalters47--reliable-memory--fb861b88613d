module

public import Gacs.Paper.Frontier.DuetStartAssemblyGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

theorem clearStart : ClearStart := by
  intro arms g j o t m shield init eval born cap quiet
  rcases dryLetters shield init born.near cap.1 quiet with printed|⟨x,b,owner,D,u,fee,kind,home,age⟩
  · exact printed
  have dry := dryPrefix born.near quiet
  obtain ⟨a,w,d,floor,ready,date,quote,voted,_⟩ := datedSource init dry owner
  refine ⟨inkAt j o w,?_⟩
  rcases lt_or_ge t (w+(j.s.compute:Time)*j.s.low) with soon|late
  · exact throughCompute shield dry init owner (cap.1.2.1 t le_rfl le_self_add).1.cohort
      floor ready date quote voted soon
  have line := armOrder dry owner floor ready date quote voted fee kind home age
  obtain ⟨v,start,stop,budget,cand,full⟩ :=
    arms init born.near cap.1 quiet owner floor ready date quote voted fee kind home age line late
  exact fromSettled eval init born shield dry owner floor ready date quote voted
    start stop budget cand full

theorem startAssembly : StartAssembly := by
  intro arms hit
  apply readLetters.1
  intro g j init seen eval o t birth cap rest
  obtain ⟨m,shield⟩ := firstCover birth
  by_cases quiet : NoHit (g:=g) j o
  · obtain ⟨d,ink⟩ := clearStart arms shield init eval birth cap quiet
    exact ⟨d,m,ink⟩
  unfold NoHit at quiet
  push Not at quiet
  obtain ⟨y,z,hurt⟩ := quiet
  by_cases old : t ≤ z+100000000*j.s.high → OlderRoute (g:=g) j o t
  · exact hit shield init seen eval birth cap rest hurt old
  push Not at old
  obtain ⟨d,ink⟩ := (lastPrinted shield init birth.near cap.1 hurt old.1).resolve_left old.2
  exact ⟨d,m,ink⟩
#print axioms startAssembly

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

