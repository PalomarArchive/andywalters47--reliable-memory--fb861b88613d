module

public import Gacs.Paper.Frontier.RainGlassFireGoal

/-! Both installed actions on the physical strip, including repeated writes at one age. -/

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

theorem fire : FireGoal := by
  intro g K a δ j o b u v₀ row i site q t hq ht call l k lim age
  have cap := Nat.mul_le_mul_right (Rain.width j.s) (show l.val+1 ≤ 3 from l.isLt)
  rw [Nat.succ_mul] at cap
  have late : tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q := by
    unfold Rain.turn Rain.width at age
    unfold Rain.width at cap
    omega
  obtain ⟨mem,live,loc,old,tape,col,aux,adv,act⟩ :=
    header a j row site hq ht call late
  have job : Ballot.slot j.s l i k (eye a j o i q) :=
    ⟨mem,live,loc,old.trans age⟩
  exact ⟨job,tape,col,act.trans (Ballot.applyPass j.s
    (Stage.Pending.room_of_width j.s a.margins.smallGap) i l k _ job lim aux false adv)⟩

theorem tally : TallyGoal := by
  intro g K a δ j o b u v₀ row i site q t hq ht call early late
  obtain ⟨mem,live,loc,old,tape,_,aux,adv,act⟩ :=
    header a j row site hq ht call late
  exact ⟨loc,tape,act.trans (Ballot.applyVote j.s
    (Stage.Pending.room_of_width j.s a.margins.smallGap) _ mem live
      (old.symm ▸ early) (old.symm ▸ late) aux false adv)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

