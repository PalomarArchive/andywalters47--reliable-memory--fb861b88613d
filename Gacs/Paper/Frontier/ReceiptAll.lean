module

public import Gacs.Paper.Frontier.ReceiptCodeTape
public import Gacs.Paper.Frontier.ReceiptTraffic

/-! §19.4. Receipt conditions on the operative data, parity and adjacency addresses imply the tape demanded by the common Legalize proof. On a suppressed side no source-data condition is needed. -/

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

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open _root_.Gacs.Paper.Frontier.WorkBand.Cycle
open Live.Parity.Height

def controlPitch (j : Stage D δ) (p : Fin 3) :=
  ![RelayVote.left j.s.Q,RelayVote.mid j.s.Q,RelayVote.right j.s.Q] p

theorem pitchFits (p : Fin 3) : controlPitch j p < j.s.Q := by
  obtain ⟨l,c,r⟩ := Adj.locations (s:=j.s)
  fin_cases p
  · exact l
  · exact c
  · exact r

def tagSample (j : Stage D δ) (o : ℤ) (lo hi : Time) (d : Bool) (i : ℕ) (adj : Bool) :=
  ∃ v, Gate j o lo hi i v ∧ ((memory j o i v).latch.port d).adj = adj

def tagGroup (j : Stage D δ) (o : ℤ) (lo hi : Time) (d adj : Bool) :=
  Adj.trio j.s.Q (tagSample j o lo hi d) adj

theorem sameTag {d adj : Bool}
    (all : ∀ p, tagSample j o lo hi d (controlPitch j p) adj) : tagGroup j o lo hi d adj := by
  exact ⟨adj,adj,adj,all 0,all 1,all 2,by cases adj <;> rfl⟩

include b
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading
