module

public import Gacs.Paper.Frontier.WorkBandHoldJob

/-! §§11.6, 19.1. The cost already paid for the actual interpreter at every installed level bounds a million serial square passes over the validated prefix. No extra growth or level-dependent price. -/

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


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} {cfg : Plan} {reader : Literal cfg 128}
    (a : Assembly.Sized g K reader)
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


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
    1000000 * (wordLength j.s)^2 ≤ j.s.Q := by
  let f := Access.fixed
  let m := Fabric.multiplier (Store.coefficient f j.s.plan.h) j.s.plan.h
  have w : 1000000 * m^2 * 64000 ≤ j.s.plan.R := by
    change 1000000 * (Fabric.multiplier (Store.coefficient Physical.fixed a.layout.h)
      a.layout.h)^2 * 64000 ≤ a.layout.R
    rw [a.width]
    exact (literalFee _ _ _).trans a.funds
  have q := Fabric.all_levels j.s a.margins.ready.1 _ w
  have fits : wordLength j.s ≤ Upper.total j.s (Desk.slots f j.s) := by
    change Desk.stem f j.s + 1 ≤ Desk.stem f j.s + (3+_)
    omega
  have cap : wordLength j.s ≤ m*(Fabric.basis j.s+1) :=
    fits.trans (Fabric.linear j.s (Desk.slots f j.s) _ (Store.affordable j.s f))
  apply (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left cap 2)).trans
  rw [Nat.mul_pow,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans q
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
