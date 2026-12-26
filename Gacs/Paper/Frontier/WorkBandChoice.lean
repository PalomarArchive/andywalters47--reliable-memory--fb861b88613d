module

public import Gacs.Paper.Frontier.WorkBandBroadcast
public import Gacs.Paper.Frontier.WorkBandRight
public import Gacs.Paper.Frontier.RetirementVotes

/-! §§19.6–7 → 20.2, 16.4. Two correctly fed executions force
the actual retirement decision in *every* column. No statement
about votes in the third execution is used. -/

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


theorem Two.valid {z : Ten.Input j.U.S} (good : Two j o lo hi z) :
    ∃ bad : Fin 3, ∀ r : Fin 3, r ≠ bad → Feeds j o lo hi r z := by
  replace good := good.1
  by_cases all : ∀ r, Feeds j o lo hi r z
  · exact ⟨0,fun r _ => all r⟩
  push Not at all
  obtain ⟨bad,h⟩ := all
  exact ⟨bad,fun r other => (good r bad other).resolve_right h⟩

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Live.Caller.Ballots
open Stage.Pending
variable {z : Ten.Input j.U.S}

theorem vote_issued (z : Ten.Input j.U.S) :
    (!Control.retainVote (issued a j z)) =
      decide (z.center.2.1.kind = .vac ∨ (issued a j z).kind = .vac) :=
  Writer.retire_updated (machine (Live.Recover.Receiver.literal 305 128)) (message a.frame j.n z)

theorem fitsLane (d : Control.D j.s.next) (l : Eval.Lane) :
    Binary.width j.s.next ≤ j.s.Q ∧ Eval.target j.s l < j.s.Q := by
  have h : Binary.width j.s.next ≤ j.s.Q := by
    by_contra! over
    have excess : j.s.Q+1 < j.s.Q := (accommodation a j ⟨_,over⟩).2
    omega
  obtain ⟨k,_⟩ := Eval.labelled d l
  have fit := (accommodation a j ⟨_,k⟩).2
  rw [Eval.exact_place h, Nat.add_comm 1]
  exact ⟨h,fit⟩

variable (b : Stretch j o lo hi pivot) (data : Two j o lo hi z)
include b data

theorem sound (on : i < j.s.Q) :
    Ballot.sound j (Caller.panels a j) (point j o i) lo hi
      (decide (z.center.2.1.kind = .vac ∨ (issued a j z).kind = .vac)) := by
  intro u w lower upper step phase _
  have date : u ∈ Set.Icc lo hi := ⟨lower.le,step.before.le.trans upper⟩
  change heightAt j o i u + 1 = j.s.process at phase
  obtain ⟨bad,ok⟩ := data.valid
  refine ⟨bad,?_⟩
  intro r h
  have six : (Caller.bank a.frame j.n (j.h (point j o i) u)).votes.localBits r =
      Eval.expected (issued a j z) := by
    funext l
    obtain ⟨width,inside⟩ := fitsLane a j (issued a j z) l
    have k := Ballots.spanSize j.s r b.room
    exact Ballots.broadcast b (sized a) on inside (ok r h) width date (by unfold Ballots.hops;omega)
  unfold Caller.panels
  rw [six]
  exact (Eval.check _).trans (vote_issued a j z)

theorem retire (on : i < j.s.Q) :
    (stateRow j.r j.h o hi i).doomed = decide (z.center.2.1.kind = .vac ∨ (issued a j z).kind = .vac) := by
  -- After maintenance, the deciding vote may have come from a different pitch.
  -- Follow strict earlier reads back to its first appearance in this period.
  have start := fun k hk => openingBelow b.strip (k:=k) hk b.room b.start b.time
  obtain ⟨n,slot,h⟩ := Ballot.first_source (d:=(stateRow j.r j.h o hi i).doomed)
    b.strip start b.time on ⟨Ballot.above b.strip on b.room b.late b.time,rfl⟩
  exact (Ballot.votes (Caller.installed a j) (b.run slot) (Ballot.notCut b.strip slot b.time)
    (start n slot) h).agree (sound a j b data slot)

theorem kept_pair (continues : ¬ Doom.agreed j o hi) :
    z.center.2.1.kind ≠ .vac ∧ (issued a j z).kind ≠ .vac := by
  have safe : ¬(z.center.2.1.kind = .vac ∨ (issued a j z).kind = .vac) :=
    fun bad => continues (fun _ on => (retire a j b data on).trans (decide_eq_true bad))
  exact not_or.mp safe

theorem together : ¬ Doom.dissent j o hi := by
  rintro ⟨i,on,bad⟩
  exact bad ((retire a j b data (Nat.lt_of_succ_lt on)).trans (retire a j b data on).symm)

end
end Gacs.Paper.Frontier.WorkBand
