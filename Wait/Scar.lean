module

public import Wait.After
public import Gacs.Paper.Frontier.CurtainRun

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.1. One mask of two pairs of symbols, fixed before the
passes are looked at: every other column is far from every strike of the whole waiting period. -/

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
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o X Y : ℤ} {a b c c' t u w : Time} {i k : ℕ}

theorem pitch_gap (j : MachineStage g) (o : ℤ) (i k : ℕ) :
    |pitch j o i-pitch j o k| = |(i:ℤ)-k| * (j.s.B:ℤ) := by
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have eq : pitch j o i-pitch j o k = ((i:ℤ)-k)*j.s.B := by
    simp only [pitch,Nineteen.place]; ring
  rw [eq,abs_mul,abs_of_pos B]

/-- All columns near any strike, and all unguarded ones, lie in one stretch of 2000. -/
theorem struck_stretch {q : j.RecoveryWindow} (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w) :
    ∃ z : ℕ, ∀ k < j.s.Q, (Curtain.bad q k ∨
      ∃ X c, j.strike oY (leadIn j.s u) oV X c ∧ |X-pitch j oY k| < 460*(j.s.B:ℤ)) →
        z ≤ k ∧ k ≤ z+2000 := by
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have pos := Damage.positive j.s
  by_cases some : ∃ X c, j.strike oY (leadIn j.s u) oV X c
  swap
  · obtain ⟨z,all⟩ := Curtain.cover q
    refine ⟨z,fun k _ h => ?_⟩
    rcases h with h|⟨X,c,h,_⟩
    · have := all k h; omega
    exact (some ⟨X,c,h⟩).elim
  obtain ⟨X,c,hit⟩ := some
  have near (k : ℕ) (on : k < j.s.Q) (h : Curtain.bad q k ∨
      ∃ X c, j.strike oY (leadIn j.s u) oV X c ∧ |X-pitch j oY k| < 460*(j.s.B:ℤ)) :
      |X-pitch j oY k| < 480*(j.s.B:ℤ) := by
    rcases h with ⟨_,t,dt,bad⟩|⟨Y,c',other,close⟩
    · by_contra! far
      apply bad
      rw [qy]
      rw [qu,qv] at dt
      have base : leadIn j.s u+2*j.s.high ≤ leadIn j.s u+2*j.s.high := le_rfl
      have quiet := hit_columns H.band hit base (dt.2.trans H.stop) k on
        ((mul_le_mul_of_nonneg_right (by norm_num : (30:ℤ) ≤ 480) B.le).trans far)
      have lead : leadIn j.s u+3*j.s.high = u := tsub_add_cancel_of_le H.cost
      refine (j.quiet_test quiet le_add_self (by simp) ?_ le_rfl).2
      have at_ := dt.1
      rify at lead at_ pos ⊢
      linarith only [lead,at_,pos]
    have pair := (j.near_hit H.band hit other).1
    unfold Restore.near at pair
    have tri := abs_sub_le X Y (pitch j oY k)
    have : |X-Y| ≤ 12*(j.s.B:ℤ) := by
      rw [abs_le]; omega
    omega
  by_cases one : ∃ k < j.s.Q, |X-pitch j oY k| < 480*(j.s.B:ℤ)
  swap
  · exact ⟨0,fun k on h => (one ⟨k,on,near k on h⟩).elim⟩
  obtain ⟨p,_,hp⟩ := one
  refine ⟨p-1000,fun k on h => ?_⟩
  have hk := near k on h
  have tri := abs_sub_le (pitch j oY p) X (pitch j oY k)
  rw [abs_sub_comm (pitch j oY p) X,pitch_gap] at tri
  have gap : |(p:ℤ)-k| * (j.s.B:ℤ) < 960*j.s.B := by omega
  have := lt_of_mul_lt_mul_right gap B.le
  rw [abs_lt] at this
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.struck_stretch
