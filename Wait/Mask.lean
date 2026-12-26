module

public import Wait.Scar

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.1. The mask itself, and the columns outside it. -/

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
variable {g : Goal} {j : MachineStage g} {o X Y : ℤ} {a b c t u w : Time} {i k r : ℕ}

theorem wide_symbol {s : Level} (scale : Live.Parity.Height.Scale s.plan r)
    (room : Lift21.wideEnough ≤ s.plan.R) : 2*Curtain.radius+3000 ≤ 54*s.P := by
  have huge := (by decide : 210 * (1000000000:ℕ)^5 < Lift21.wideEnough).trans_le room
  rw [scale.rate] at huge
  have base : 1000000000 < s.plan.a := by
    by_contra! h
    exact huge.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have : s.plan.a ≤ s.P := (Eleven.divides_colony s.plan s.n).1
  have rad : Curtain.radius = 1000000063 := rfl
  rw [rad]
  clear huge scale room
  calc 2*1000000063+3000 ≤ 54*1000000000 := by norm_num
    _ ≤ 54*s.P := Nat.mul_le_mul_left _ (base.le.trans this)

/-- A column that no strike of the waiting period comes near. -/
structure Away (oY : ℤ) (oV : Time) (q : j.RecoveryWindow) (u : Time) (i : ℕ) : Prop where
  mid : Stage.inside j.s i Curtain.radius
  clean : j.cleanStrip q.y i Curtain.radius q.u q.v
  far : ∀ X c, j.strike oY (leadIn j.s u) oV X c → 460*(j.s.B:ℤ) ≤ |X-pitch j oY i|
  lo : 1000 ≤ i
  hi : i+1000 ≤ j.s.Q/2

theorem mask {q : j.RecoveryWindow} (H : Between j oY oA oV u w)
    (qy : q.y = oY) (qu : q.u = u) (qv : q.v = w) :
    ∃ scar : Fin 2 → ℕ, ∀ p, Twenty.outside scar p → p < Live.Parity.Height.checks j.s+8 →
      ∀ bit, bit < 54*j.s.P → Away oY oV q u (54*j.s.P*p+bit) := by
  obtain ⟨z,all⟩ := struck_stretch H qy qu qv
  let A := Ribbon.receiver305 g
  let W := 54*j.s.P
  have sz : 2*Curtain.radius+3000 ≤ W := wide_symbol A.scale A.margins.smallGap
  have pos : 0 < W := by omega
  have usd : 11*((Live.Parity.Height.checks j.s+8)*W) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have rad : Curtain.radius = 1000000063 := rfl
  let scar : Fin 2 → ℕ := fun n => if n = 0 then 0 else (z-Curtain.radius)/W
  refine ⟨scar,?_⟩
  intro p away hp bit hbit
  change bit < W at hbit
  have two : 2 ≤ p := by
    have left : ¬(0 ≤ p ∧ p < 0+2) := away 0
    omega
  have low := Nat.mul_le_mul_left W two
  have high := Nat.mul_le_mul_right W (show p+1 ≤ Live.Parity.Height.checks j.s+8 from hp)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  have mid : Stage.inside j.s (W*p+bit) Curtain.radius := by
    unfold Stage.inside
    omega
  have hit (k : ℕ) (near : Stage.around (W*p+bit) Curtain.radius k)
      (h : Curtain.bad q k ∨ ∃ X c, j.strike oY (leadIn j.s u) oV X c ∧
        |X-pitch j oY k| < 460*(j.s.B:ℤ)) : False := by
    unfold Stage.inside at mid
    unfold Stage.around at near
    obtain ⟨start,stop⟩ := all k (by omega) h
    apply away 1
    change (z-Curtain.radius)/W ≤ p ∧ p < (z-Curtain.radius)/W+2
    exact Curtain.pair pos hbit (by omega) (by omega)
  change Away oY oV q u (W*p+bit)
  refine ⟨mid,?_,?_,?_,?_⟩
  · intro k near t date
    by_contra no
    refine hit k near (.inl ⟨?_,t,date,no⟩)
    unfold Stage.inside at mid
    unfold Stage.around at near
    omega
  · intro X c st
    by_contra! no
    exact hit _ (by unfold Stage.around; omega) (.inr ⟨X,c,st,no⟩)
  · omega
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.mask
