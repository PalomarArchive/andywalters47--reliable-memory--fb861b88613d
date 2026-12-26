module

public import Gacs.Paper.Gap15.ClockCohortWrite

/-! G · §16.4 → §20.2. A late undoomed row cannot reach the decision age again during the terminal allowance. Each member is tested against its actual age and decision bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem away_process (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    {z : Age s} (h : edgeAge (newRange s) z) : z.val ≠ s.process := by
  have high : 10^16 ≤ s.plan.R := (by decide : 10^16 ≤ Lift21.wideEnough).trans room
  have pay := Nat.mul_le_mul_right s.Q high
  have k := s.plan.positive
  have l : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have q := (stages s).1
  have left : s.plan.R*s.Q ≤ s.process := by
    refine le_trans ?_ (show s.plan.K*s.plan.R*s.next.P*s.Q ≤ s.process from le_add_self)
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left _ k).trans (Nat.le_mul_of_pos_right _ l)
  have right : s.process+s.plan.R*s.Q ≤ s.U :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right s.Q (Nat.le_mul_of_pos_right s.plan.R l))
      s.process).trans (show s.growing ≤ s.U from
        (show s.growing ≤ s.stop from le_self_add).trans le_self_add)
  unfold edgeAge newRange at h
  norm_num at pay
  omega

def undoomed (o : ℤ) (v : Time) :=
  ∀ i < j.s.Q, (stateRow j.r j.h o v i).doomed = false

def continuingRow (o : ℤ) (v : Time) :=
  Nineteen.cohort j.r j.h o v ∧ j.undoomed o v

structure CutStart (o : ℤ) (a b : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  start : j.BodyStrip o a b k
  endAt : EarlyStrip.margin j (nearEnd j.s a) = b
  high : ¬j.belowAt o k b
  dry : j.clearBand o a (splitEnd j.s b)
  okay : j.undoomed o b

namespace CutStart
variable {j : Stage p e} (cs : j.CutStart o a b k)

include cs

theorem warm : a+2*j.s.high ≤ b := by
  apply le_trans _ cs.endAt.le
  exact add_le_add (le_self_add.trans (FinishSpan.starts j a))
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

theorem before : a ≤ b := by exact le_self_add.trans cs.warm

theorem old (on : n < j.s.Q) :
    j.s.U ≤ (stateRow j.r j.h o b n).age.val + 2*j.s.Q := by
  have i := Nat.lt_of_succ_lt cs.start.inside.2
  have move := pitch_distance (n := j.s.Q) (cs.start.rows b ⟨cs.before,le_rfl⟩).2.1
    on k i (by omega) (by omega)
  have h := cs.high
  unfold belowAt at h
  omega

theorem safe : j.pitchGuard o a (splitEnd j.s b) := by
  intro i l t d
  rcases le_total t b with h|h
  · exact cs.start.safe i l _ ⟨d.1,h⟩
  have early : a+j.s.high ≤ b :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans cs.warm
  apply Fourteen.cover
  rintro w lo hi ⟨z,loc,bad⟩
  have lb : a < w+3*j.s.high := by
    change t < w+4*j.s.high at lo
    rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at lo
    exact lt_of_add_lt_add_right ((early.trans h).trans_lt lo)
  have first := cs.start.rows b ⟨cs.before,le_rfl⟩
  exact cs.dry z (j.within_arm (j.row_resident first l) loc) w lb
    (hi.trans (add_le_add_left d.2 _)) bad

end CutStart


end Stage

end
end Gacs.Paper.Frontier
