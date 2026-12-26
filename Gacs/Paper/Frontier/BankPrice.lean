module

public import Gacs.Paper.Frontier.BankCopy
public import Gacs.Paper.Frontier.BankExtract

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

/- Same funded limit as WorkBandJobDates, exposed independently
of the earlier prepare schedule. -/
open Live.Recover Live.Recover.Tree
abbrev ranCost (s : Level) := Ribbon.duration s (Recover.panel s Access.fixed)
theorem literalFee (P : Nine.Rules) (A h : ℕ) :
    1000000 * (Fabric.multiplier A h)^2 * 64000 ≤ Fabric.threshold P A h := by
  let m := Fabric.multiplier A h
  have high : 312 ≤ m := by unfold m Fabric.multiplier; omega
  have c : 1 ≤ Uniform.coefficient P m := by
    unfold Uniform.coefficient Uniform.factor
    exact le_trans (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _)
  have rate : 66*m ≤ Fabric.textRate P A h := by
    unfold Fabric.textRate m; omega
  apply le_trans _ (le_max_right _ _)
  apply Nat.mul_le_mul_right
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ (3*1*66^2*312) * m^2 := Nat.mul_le_mul_right _ (by decide)
    _ = (3*1)*(66*m)^2*312 := by ring
    _ ≤ Fabric.timeFee P A h :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ c)
        (Nat.pow_le_pow_left rate 2)) high

theorem validatorFits :
    1000000 * (Recover.panel j.s Access.fixed)^2 ≤ j.s.Q := by
  let f := Access.fixed
  let m := Fabric.multiplier (Store.coefficient f j.s.plan.h) j.s.plan.h
  have w : 1000000 * m^2 * 64000 ≤ j.s.plan.R := by
    change 1000000 * (Fabric.multiplier (Store.coefficient Physical.fixed a.layout.h)
      a.layout.h)^2 * 64000 ≤ a.layout.R
    rw [a.width]
    exact (literalFee _ _ _).trans a.funds
  have q := Fabric.all_levels j.s a.margins.ready.1 _ w
  have fits : Recover.panel j.s Access.fixed ≤ Upper.total j.s (Desk.slots f j.s) := by
    change Desk.stem f j.s + 1 ≤ Desk.stem f j.s + (3+_)
    omega
  have cap : Recover.panel j.s Access.fixed ≤ m*(Fabric.basis j.s+1) :=
    fits.trans (Fabric.linear j.s (Desk.slots f j.s) _ (Store.affordable j.s f))
  apply (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left cap 2)).trans
  rw [Nat.mul_pow,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans q
theorem readerFits :
    2*j.s.Q + 3*ranCost j.s + 2*j.s.Q ≤ (visit j.s 0).code := by
  have m := Recover.packed j.s a.scale a.width
  have p := Recover.plenty j.s a.scale
  have k := Nat.mul_le_mul_right (Parity.charge (54*j.s.P)) (show
      1 + Tape.solver.instructions ≤ localLimit from by
        have := Tape.chargedWork
        unfold localLimit
        omega)
  have q := (stages j.s).1
  have l := (Test.affording (show 0 < Recover.panel j.s Access.fixed from Nat.zero_lt_succ _)).trans
    (validatorFits a j)
  unfold localLimit at k
  rw [ranCost,Ribbon.duration,Ribbon.metered,Recover.ticks,Recover.sums,Recover.sweepTime,
    Parity.scans,Parity.span,Visit.code]
  simp only [visit]
  omega


def lit (s : Level) (r : Fin 3) := fetch s r + 2*s.Q
def masked (s : Level) (r : Fin 3) := lit s r + 3*ranCost s

theorem finished (r : Fin 3) :
    duplex j.s r ≤ lit j.s r ∧ j.s.compute ≤ lit j.s r ∧
    masked j.s r < reduceAt j.s r ∧ masked j.s r ≤ leave j.s r := by
  have cost : 2*j.s.Q + 3*ranCost j.s + 2*j.s.Q ≤ Pulse.fee j.s := readerFits a j
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  unfold masked lit;omega

end
end Gacs.Paper.Frontier.WorkBand.Banks
