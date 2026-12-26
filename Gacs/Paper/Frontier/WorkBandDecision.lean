module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandFive
public import Gacs.Paper.Frontier.WorkBandChoice

/-! §19 → §14. At each decision age, including repeated calls, the real supplied result is the upper vacancy, requests on the two sides, and color. Only the first three Boolean values affect the local control decision. -/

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


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

theorem counted (y : Bool) (f : Fin 3 → Bool) (bad : Fin 3) (h : ∀ r, r ≠ bad → f r = y) :
    Live.elect f = y := by
  obtain ⟨i,e,a⟩ := Ballot.representative f bad
  exact a.symm.trans (h i e)

/-- Every physical panel, including a malformed one, is counted
literally. No relation to a simulated kind is required here. -/
theorem literal_panel (votes : Live.Votes) :
    Live.decision votes = Eval.decision (fun k => votes.localBits k.1 k.2) := by
  have count (f : Fin 3 → Bool) : Live.elect f = Eval.count f := by
    unfold Live.elect Live.majority Eval.count Nine.vote
    cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
  unfold Live.decision Eval.decision
  simp only [count]
  rfl

theorem marks (d : Control.D s) (votes : Live.Votes) (bad : Fin 3)
    (h : ∀ r, r ≠ bad → votes.localBits r = Eval.expected d) :
    Live.decision votes = Eval.marked d := by
  rw [literal_panel]
  exact Eval.counted d _ bad (fun r side l => congrFun (h r side) l)

include b
theorem correct (data : Two j o lo hi arg) (clean : j.proper arg)
    (on : i < j.s.Q) (time : t ∈ Set.Icc lo hi)
    (old : heightAt j o i t + 1 = j.s.process) :
    Live.decision (Caller.bank a.frame j.n (j.h (point j o i) t)).votes =
      Eval.marked (j.U.Tr arg).1 := by
  rw [← Finish.issuedExact a j clean]
  obtain ⟨bad,ok⟩ := data.valid
  apply marks _ _ bad
  intro r h
  funext l
  obtain ⟨width,inside⟩ := fitsLane a j (issued a j arg) l
  have k := Ballots.spanSize j.s r b.room
  exact Ballots.broadcast b (sized a) on inside (ok r h) width time (by unfold Ballots.hops;omega)

end Decision

end
end Gacs.Paper.Frontier.WorkBand
