module

public import Gacs.Paper.Frontier.RainGlassPhaseGoal

/-! An inactive input is identical to the one at first entrance throughout its physical pulse window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}

theorem ticket (row : Studio j o u v₀ b) (site : i < j.s.Q)
    (lim : z < (Ballot.plan j.s l).duration) (ok : own k)
    (start : u ≤ q) (stop : t ≤ v₀) (event : PhysicalRead j.A (pitch j o i) q t)
    (lo : edgeAge j.s l z ≤ tickAt j (pitch j o i) q)
    (hi : tickAt j (pitch j o i) q < edgeAge j.s l z + 3) :
    tapeAt (a:=a) j o i t k =
      if tickAt j (pitch j o i) q = edgeAge j.s l z + 1 then
        actBit (Live.Caller.PulseIO.operand (eye a j o i q))
          (tapeAt (a:=a) j o i q k) ((Ballot.gate j.s l z i).action k)
      else tapeAt (a:=a) j o i q k := by
  obtain ⟨c,e⟩ := exists_add_of_le lo
  have small : c < 3 := by omega
  have price := fee j.s l a.scale
  have due : tickAt j (pitch j o i) q = Rain.turn j.s l + (2*j.s.Q+3*z+c) := by
    rw [e,edgeAge,Nat.add_assoc]
  obtain ⟨job,old,_,out⟩ :=
    fire a j row i site q t start stop event l _ (by omega) due
  have paid := Pulse.header (s:=j.s) a.scale (Ballot.bankLimit l)
  have safe := Pulse.dedicated paid.toDedicated z
  rw [out,Ballot.firingGate lim small job ok ((safe i site).1.2.2 k),old,e]
  simp only [Nat.add_right_inj]

theorem still : StillGoal := by
  intro g K a δ j o b u v₀ row l z size i site k ok off t here lo hi
  have cut₀ := podium (a:=a) row site size.le
  have le := atOrBefore cut₀ here lo
  have before : Rain.base j.s ≤ tickAt j (pitch j o i) (bankTime (a:=a) j o u v₀ l i z) := by
    rw [cut₀.2.2.1]
    exact (extent _ _).1.trans (Nat.le_add_right _ _)
  apply preserve a j row i site _ t cut₀.1.le le here.2 before
    (fun m => m k = board (a:=a) j o u v₀ l z i k) rfl
  intro q w start after endAt act good
  have low := cut₀.2.2.1.ge.trans (minAge (a:=a) row site cut₀.1.le after (endAt.trans here.2) act)
  have high := (ordered a j row i site q t start (act.before.le.trans endAt) here.2).trans_lt hi
  rw [ticket (a:=a) row site size ok start (endAt.trans here.2) act low high,off,actBit,ite_self]
  exact good

end
end Gacs.Paper.Frontier.Cradle.Glass


