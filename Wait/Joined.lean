module

public import Wait.Lately
public import Wait.Cover
public import Wait.Symbol

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.11–12, 20.2. The joint: two undamaged passes that end with one
computed header, and at most one strike anywhere in the waiting period, leave the voted word for the next
capture. Nothing is asked of the date of the strike or of the marks it leaves. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {a b t u z w snap : Time} {i m n : ℕ}
  {q : j.RecoveryWindow} {scar : Fin 2 → ℕ} {z₀ : Ten.Input j.U.S} {r : Fin 3}

/-- **The voted word is there at the next capture, wherever the strike falls.** -/
theorem voted_between (init : j.startBirth) (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w)
    (h : Six.Schedule q) (both : Any.Twin h z₀ r) :
    ∃ b, Caller.WideHold (Ribbon.receiver305 g) j oY w (Any.output z₀ b) := by
  obtain ⟨scar,away⟩ := mask H qy qu qv
  obtain ⟨snap,b,seen,held⟩ := Any.voteAt h both (covered h away)
  have raw := held.raw
  let hits := fun c => ∃ X, j.strike oY (leadIn j.s u) oV X c
  obtain ⟨M,sM,Ms,row,late,long',apart⟩ := late_row (hits:=hits)
    (fun c d ⟨_,x⟩ ⟨_,y⟩ => (j.near_hit H.band x y).2.2) (by
      rintro c uc cv ⟨X,on,_,bad⟩
      rw [qu] at uc
      rw [qv] at cv
      refine ⟨X,?_,(tsub_le_self.trans_lt uc).trans_le le_self_add,
        cv.trans (add_le_add_left H.stop _),bad⟩
      rw [qy] at on
      change _ ≤ X ∧ X < _ at on
      unfold Ten.lo Ten.hi Ten.pad at on
      simp only [Bool.false_eq_true,ite_false] at on
      unfold Stage.reach
      omega) h seen
  have long : q.u+8*length j.s ≤ (M:Time) := by
    refine le_trans (add_le_add_right ?_ _) long'
    unfold length halfRead
    rw [←mul_assoc (8:Time)]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have Mw : (M:Time) ≤ w := Ms.le.trans (h.above.date.2.trans_eq qv)
  refine ⟨b,scar,fun f out k => ?_⟩
  have A := away f.val out f.isLt k.val (k.isLt.trans_eq (Height.width j.s (Ribbon.receiver305 g).scale))
  have keep := column init H A (qy ▸ row) Mw (qy ▸ late) (qu ▸ long) (fun X c st => apart c ⟨X,st⟩)
  refine ⟨M,keep.1,keep.2,?_⟩
  have word := raw f out k M sM Ms
  rw [qy] at word
  exact (word keep.2).trans (bit_symbol _ f k)

/-- The same for a repeated read of a pending dwell. -/
theorem voted_wide (init : j.startBirth) {e : j.Pending} (pair : e.Successive u z w) (stop : w ≤ e.v)
    (qy : q.y = e.y) (_qa : q.a = e.a) (qu : q.u = u) (qv : q.v = w)
    (h : Six.Schedule q) (both : Any.Twin h z₀ r) :
    ∃ b, Caller.WideHold (Ribbon.receiver305 g) j e.y w (Any.output z₀ b) :=
  voted_between init (between_of pair stop) qy qu qv h both

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.voted_wide
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.voted_between
