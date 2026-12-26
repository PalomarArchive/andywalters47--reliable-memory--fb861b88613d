module

public import Gacs.Paper.Frontier.WorkBandFullWord

/-! §19.5–11. At every utility and control address a physical majority chooses the exact interpreter bit when at least two passes read the same triple. The draw address is separate. -/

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


namespace Finish
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots Live.Systematic
variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

open Live.Caller.Panel
open Caller
variable (data : Two j o lo hi x)
include b data

theorem elected (i : Fin (Desk.stem Access.fixed j.s)) :
    captured a j o lo hi i.val = projected a j x (Fin.castAdd 1 i) := by
  have pos := fits a j i
  have here := Nat.lt_of_succ_lt pos
  have scan := surveyed a j b.strip b.time b.late b.start b.room
  obtain ⟨t,vote⟩ := picked a j scan here b.start b.room i.isLt pos
  let f := fun l => Caller.passes a j (atPitch a j o t i.val) false l
  have rightAt (l : Fin 3) (feed : Feeds j o lo hi l x) :
      f l = projected a j x (Fin.castAdd 1 i) := by
    obtain ⟨c,d,q,v,w⟩ := proofOfVote a j scan here b.start b.room i.isLt pos (some l)
      vote.date vote.prior
    have equal : terminal a.frame j.n (atPitch a j o c (i.val+1)) = f l := w.arrived.trans w.equal
    by_contra bad
    exact read a j b i feed vote.date.2 ⟨c,d,q,v,w,fun same => bad (equal.symm.trans same)⟩
  obtain ⟨l,_,v⟩ := Ballot.representative f 0
  obtain ⟨k,other,w⟩ := Ballot.representative f l
  rcases data.1 k l other with good|good
  · exact vote.majority.trans (w.symm.trans (rightAt k good))
  exact vote.majority.trans (v.symm.trans (rightAt l good))

end Finish

end
end Gacs.Paper.Frontier.WorkBand
