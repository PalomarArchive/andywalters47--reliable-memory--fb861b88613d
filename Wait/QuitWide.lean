module

public import Wait.Joined
public import Wait.QuitPath
public import Wait.Choose
public import Vote.Agreed
public import Gacs.Paper.Frontier.HueKept

/-! CLAUDE_1 (helper), 23 December 2026. §§17.5, 19.11–12, 20.2. The joint for the leave order: two undamaged
passes that print the leave tag, and at most one strike anywhere in the waiting period, leave the new vacant
letter in Hold for the next capture, at the columns of every symbol outside two pairs. -/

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
open Gacs.Paper.Frontier.WorkBand (rowHue ink_on hue_kept)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {a b t u z w snap : Time} {i m n : ℕ}
  {q : j.RecoveryWindow} {scar : Fin 2 → ℕ} {r : Fin 3}

/-- Two undamaged passes with one input that orders the letter to leave print the same data and the leave tag. -/
theorem quit_twin {s : Six.Schedule q} {z₀ : Ten.Input j.U.S}
    (gone : (Shelter.Any.issuedBy (g:=g) z₀).kind = .vac)
    (pass : ∀ k, k ≠ r → ∃ p : Duet.Any.Record q k, Duet.Any.fitsSix q s k p ∧ p.vote.arg = z₀) :
    Any.Quit.Twin s z₀ r := fun k ne => by
  obtain ⟨p,ok,eq⟩ := pass k ne
  have lv := p.vote.leaving (by rw [eq]; exact gone)
  have lv' : Any.Leaving q k (s.ca k) (s.cb k) := by
    rw [← ok.2.1,← ok.2.2.1]; exact lv
  have pr' : Any.Printed q z₀ k (s.ca k) (s.cb k) := by
    rw [← ok.2.1,← ok.2.2.1,← eq]; exact p.vote.printed
  exact ⟨ok.2.2.2,pr',lv',p.vote.toFlight,ok.1,ok.2.1,ok.2.2.1⟩

/-- **The new vacant letter is in Hold at the next capture, wherever the strike falls.** -/
theorem quit_between (init : j.startBirth) (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w)
    (h : Six.Schedule q) {z₀ : Ten.Input j.U.S} (both : Any.Quit.Twin h z₀ r) :
    Caller.WideHold (Ribbon.receiver305 g) j oY w (Any.output z₀ false) := by
  obtain ⟨scar,away⟩ := mask H qy qu qv
  obtain ⟨snap,seen⟩ := Any.reading h
  have raw := Any.Quit.raw both (covered h away) seen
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
  refine ⟨scar,fun f out k => ?_⟩
  have A := away f.val out f.isLt k.val (k.isLt.trans_eq (Height.width j.s (Ribbon.receiver305 g).scale))
  have keep := column init H A (qy ▸ row) Mw (qy ▸ late) (qu ▸ long) (fun X c st => apart c ⟨X,st⟩)
  refine ⟨M,keep.1,keep.2,?_⟩
  have word := raw f out k M sM Ms
  rw [qy] at word
  exact (word keep.2).trans (bit_symbol _ f k)

/-- One of the first symbols is outside two pairs. -/
theorem some_outside (scar : Fin 2 → ℕ) : ∃ p, p ≤ 4 ∧ Twenty.outside scar p := by
  by_contra none
  push Not at none
  have a := none 0 (by omega)
  have b := none 2 (by omega)
  have c := none 4 le_rfl
  unfold Twenty.outside at a b c
  push Not at a b c
  obtain ⟨x,x1,x2⟩ := a
  obtain ⟨y,y1,y2⟩ := b
  obtain ⟨z,z1,z2⟩ := c
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp only [Fin.zero_eta,Fin.mk_one] at x1 x2 y1 y2 z1 z2 <;> omega

/-- **The row has one color from the opening to the next capture, wherever the strike falls.** The pivot carries it to a
late full row and a column away from the strike carries it on. -/
theorem hue_between (init : j.startBirth) (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w) (h : Six.Schedule q)
    (first : Thirteen.full (stateRow j.r j.h oY u)) : rowHue j oY w = rowHue j oY u := by
  obtain ⟨scar,away⟩ := mask H qy qu qv
  obtain ⟨snap,seen⟩ := Any.reading h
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
  have ink := ink_on (Ribbon.receiver305 g) j
  obtain ⟨p,p4,out⟩ := some_outside scar
  have pos : 0 < 54*j.s.P := by
    let B := Ribbon.receiver305 g
    have sz : 2*Curtain.radius+3000 ≤ 54*j.s.P := wide_symbol B.scale B.margins.smallGap
    omega
  have A := away p out (by omega) 0 pos
  have on : 54*j.s.P*p+0 < j.s.Q := by have := A.hi; omega
  have keep := column init H A (qy ▸ row) Mw (qy ▸ late) (qu ▸ long) (fun X c st => apart c ⟨X,st⟩)
  have full₂ : Thirteen.full (stateRow j.r j.h oY M) := (show members j.r j.h oY M from qy ▸ row).1
  have two : rowHue j oY w = rowHue j oY M :=
    hue_kept (i:=54*j.s.P*p+0) ink on full₂ H.last.1 keep.1.run ⟨Mw,le_rfl⟩
  have life := h.above.life
  rw [qy,qu] at life
  have uM : u ≤ (M:Time) := by rw [←qu]; exact le_self_add.trans long
  exact two.trans (hue_kept ink (Nat.lt_of_succ_lt h.above.core.inner.2) first full₂ life ⟨uM,Ms.le⟩)

/-- The same for a repeated read of a pending dwell. -/
theorem quit_wide (init : j.startBirth) {e : j.Pending} (pair : e.Successive u z w) (stop : w ≤ e.v)
    (qy : q.y = e.y) (_qa : q.a = e.a) (qu : q.u = u) (qv : q.v = w)
    (h : Six.Schedule q) {z₀ : Ten.Input j.U.S} (both : Any.Quit.Twin h z₀ r) :
    Caller.WideHold (Ribbon.receiver305 g) j e.y w (Any.output z₀ false) :=
  quit_between init (between_of pair stop) qy qu qv h both

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.quit_wide
