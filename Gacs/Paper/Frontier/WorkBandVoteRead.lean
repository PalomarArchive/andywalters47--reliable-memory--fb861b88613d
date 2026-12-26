module

public import Gacs.Paper.Frontier.WorkBandMature

/-! §20.4. The transfer proof needs only the last physical read before the observation. Make that read explicit even at the right endpoint. -/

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

open Control


/-- An observation past Process, on a row that began sufficiently early,
has had a physical read no earlier than Process. If the final grid point
did not change, an earlier observation of the same letter suffices. -/
theorem lastVoteRead {D : Design} {δ : ℝ} (j : Stage D δ)
    (run : MemberRun j.A x lo t)
    (safe : ∀ u ∈ Set.Icc lo t, Ballot.ageAt j x u < j.s.U-1)
    (low : Ballot.ageAt j x lo + 1 < j.s.process)
    (high : j.s.process < Ballot.ageAt j x t) :
    (∃ u ∈ Set.Ico lo t, j.h x u = j.h x t) ∨
      ∃ u ∈ Set.Ico lo t, PhysicalRead j.A x u t ∧ j.s.process ≤ Ballot.ageAt j x u := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have pos : g.n ≠ 0 := by
    intro e
    have eq : lo = t := g.first.symm.trans (e ▸ g.last)
    rw [eq] at low
    omega
  let m := g.n-1
  have key : m+1 = g.n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pos)
  have on : m < g.n := by omega
  have last : g.date (m+1) = t := key.symm ▸ g.last
  have lt := g.strict m (m+1) (Nat.lt_succ_self _) on
  have before := lt.trans_eq last
  have first := (g.point on.le).1
  by_cases same : j.h x (g.date (m+1)) = j.h x (g.date m)
  · rw [last] at same
    exact .inl ⟨_,⟨first,before⟩,same.symm⟩
  obtain ⟨u,call,hold⟩ := PairGrid.active (A:=j.A) g run on same
  have up := (ordinary_upper (j.pin_step run g on)).resolve_right (fun h =>
    (safe _ ⟨(g.point on).1,(g.point on).2.1⟩).ne h.2)
  change Ballot.ageAt j x (g.date (m+1)) ≤ Ballot.ageAt j x (g.date m)+1 at up
  rw [last] at up call
  have eq : Ballot.ageAt j x u = Ballot.ageAt j x (g.date m) := by
    unfold Ballot.ageAt
    change j.h x u = j.h x (g.date m) at hold
    rw [hold]
  have start : lo < u := by
    by_contra! h
    have prior := call.held lo h (first.trans_lt before)
    have same : Ballot.ageAt j x lo = Ballot.ageAt j x u := by
      unfold Ballot.ageAt
      change j.h x lo = j.h x u at prior
      rw [prior]
    omega
  exact .inr ⟨u,⟨start.le,call.before⟩,call,by omega⟩

end Decision

end
end Gacs.Paper.Frontier.WorkBand
