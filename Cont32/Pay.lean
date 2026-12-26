module

public import Cont32.Edge

@[expose] public section

#carry Gacs.Paper.Frontier.Stage Gacs.Paper.Nineteen.halfRead Gacs.Paper.Twelve.Level.high Gacs.Paper.Twelve.Level.low Gacs.Paper.Frontier.Stage.WindowCost.allowance
  Gacs.Paper.Frontier.Residual.price

/-! On a ground the two dwell bounds are not equal at the bottom, so the residual clock
bill of §19 needs the ground fine enough for the design. -/
namespace Moved.Gacs.Paper.Frontier.Stage
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Frontier
theorem fine (G : Ground) (p : Design) (d : ℝ) (j : Carried.Gacs.Paper.Frontier.Stage G p d) : SelfOrg.Fine G p.plan :=
  j.trial.fine
end Moved.Gacs.Paper.Frontier.Stage

namespace Moved.Gacs.Paper.Frontier.Residual
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Frontier _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Twelve _root_.Gacs.Paper.Frontier.Residual
noncomputable section
variable (G : Ground)
theorem cap (f : Layout) (n : ℕ) :
    9*((80000*slots f+20)*9^n-19)*hiFactor f.R n ≤ ((80000*slots f+20)*9^(n+1)-19)*loFactor f.R n := by
  have q : 1 ≤ P f.R n := by have := (base_factors f.large n).2; omega
  have h : hiFactor f.R n = loFactor f.R n + 2*(f.R*Q f.R n) := by
    unfold hiFactor loFactor
    rw [show P f.R n = (P f.R n-1)+1 from (Nat.sub_add_cancel q).symm,Nat.add_sub_cancel]
    ring
  have r : 0 < 9^n := pow_pos (by decide) _
  have m : 0 < slots f := by unfold slots; omega
  have large : 9^n ≤ slots f*9^n := Nat.le_mul_of_pos_left _ m
  have v : (80000*slots f+20)*9^(n+1)-19 = 9*((80000*slots f+20)*9^n-19)+152 := by
    have e : 80000*slots f*(9^n*9) = 9*(80000*(slots f*9^n)) := by ring
    have e' : 80000*slots f*9^n = 80000*(slots f*9^n) := by ring
    rw [pow_succ,add_mul,add_mul,e,e']
    omega
  rw [h,v,mul_add,add_mul _ 152]
  apply Nat.add_le_add_left
  calc
    _ = (18*((80000*slots f+20)*9^n-19))*(f.R*Q f.R n) := by ring
    _ ≤ (152*(10000*slots f*9^n))*(f.R*Q f.R n) := by
      apply Nat.mul_le_mul_right
      rw [add_mul,mul_assoc 80000,mul_assoc 10000]
      omega
    _ = 152*(10000*slots f*9^n*(f.R*Q f.R n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (price f n)

theorem ratio (f : Layout) (fine : SelfOrg.Fine G f) (n : ℕ) :
    4000*slots f*Eleven.upper G f.R n ≤ (4000*slots f+1)*Eleven.lower G f.R n := by
  have p : 80000*slots f*9^n*Eleven.upper G f.R n ≤ ((80000*slots f+20)*9^n-19)*Eleven.lower G f.R n := by
    induction n with
    | zero => simpa [Eleven.upper,Eleven.lower,SelfOrg.Fine,slots] using fine
    | succ n ih =>
      rw [Eleven.upper,Eleven.lower]
      calc
        _ = (9*hiFactor f.R n)*(80000*slots f*9^n*Eleven.upper G f.R n) := by ring
        _ ≤ (9*hiFactor f.R n)*(((80000*slots f+20)*9^n-19)*Eleven.lower G f.R n) := Nat.mul_le_mul_left _ ih
        _ = 9*((80000*slots f+20)*9^n-19)*hiFactor f.R n*Eleven.lower G f.R n := by ring
        _ ≤ _ := by
          convert Nat.mul_le_mul_right (Eleven.lower G f.R n) (cap f n) using 1
          ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20*9^n by positivity)
  convert p.trans (Nat.mul_le_mul_right (Eleven.lower G f.R n) (Nat.sub_le ((80000*slots f+20)*9^n) 19))
    using 1 <;> ring

local notation "high" => Carried.Gacs.Paper.Twelve.Level.high G
local notation "low" => Carried.Gacs.Paper.Twelve.Level.low G

theorem scaled (s : Level) (fine : SelfOrg.Fine G s.plan) :
    25*high s.next ≤ 25*low s.next + (allot s:Time)*low s := by
  have small : loFactor s.plan.R s.n ≤ 160*slots s.plan*allot s := by
    refine le_trans (show loFactor s.plan.R s.n ≤ U s.plan.R s.n by
      unfold loFactor U;gcongr;omega) ?_
    have cap : 63*s.Q ≤ slots s.plan*allot s := by
      have k : 3 ≤ slots s.plan := by unfold slots;have := s.plan.positive;omega
      have r := s.plan.large
      have p := (lengths s.plan (s.n+1)).2.2.1
      rw [allot,← mul_assoc]
      apply Nat.mul_le_mul_right
      exact (by decide : (63:ℕ) ≤ 3 * 23).trans
        (Nat.mul_le_mul k (r.trans (Nat.le_mul_of_pos_right _ p)))
    rw [_root_.Gacs.Paper.Eleven.charge]
    change 132*((slots s.plan*s.plan.R*s.next.P+9+4)*s.Q) ≤ _
    unfold allot at *
    linarith only [cap]
  have c := ratio G s.plan fine (s.n+1)
  have bill : Eleven.lower G s.plan.R (s.n+1) ≤ 160*slots s.plan*(allot s*Eleven.lower G s.plan.R s.n) := by
    rw [Eleven.lower, mul_comm (Eleven.lower G _ _),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ small
  have k : 0 < 160*slots s.plan := by unfold slots;positivity
  have b : 25*Eleven.upper G s.plan.R (s.n+1) ≤ 25*Eleven.lower G s.plan.R (s.n+1)+allot s*Eleven.lower G s.plan.R s.n := by
    apply Nat.le_of_mul_le_mul_left _ k
    linarith only [c,bill]
  change 25*(↑(Eleven.upper G s.plan.R (s.n+1)):Time) ≤
    25*↑(Eleven.lower G s.plan.R (s.n+1))+(allot s:Time)*↑(Eleven.lower G s.plan.R s.n)
  exact_mod_cast b

theorem budget (s : Level) (fine : SelfOrg.Fine G s.plan) {c D T : Time} (up : T ≤ c+high s.next) (late : c+low s.next ≤ D) :
    T < D+((allot s/4:ℕ):Time)*(low s/4) ∧
    2*s.Q+allot s/4 < s.process ∧ s.process+2*s.Q+allot s/4 < s.U := by
  have p : 81 ≤ s.next.P := by
    change 81 ≤ P s.plan.R (s.n+1)
    rw [(_root_.Gacs.Paper.Eleven.pack_eq s.plan _).1]
    refine le_trans ?_ (Nat.pow_le_pow_left s.plan.wide _)
    rw [pow_succ,pow_succ]
    exact le_trans (show 81 = 1*9*9 by rfl).le (by gcongr; exact Nat.one_le_pow _ _ (by decide))
  have m : 81*s.Q ≤ allot s :=
    Nat.mul_le_mul_right _ (p.trans (Nat.le_mul_of_pos_left _ (show 0<s.plan.R by have:=s.plan.large;omega)))
  have k : allot s ≤ s.compute := by
    unfold Level.compute allot
    rw [mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.le_mul_of_pos_left _ s.plan.positive
  have sizes := (stages s).1
  have u : (0:Time) < allot s := by exact_mod_cast (show 0 < allot s by omega)
  have n : (allot s:Time) ≤ 5*((allot s/4:ℕ):Time) :=
    by exact_mod_cast (show allot s ≤ 5*(allot s/4) by omega)
  have cost := scaled G s fine
  have pos := (Twelve.limits G s).2.2.1
  constructor
  · rify at cost pos u up late n ⊢
    nlinarith only [cost,up,late,mul_pos u pos,mul_le_mul_of_nonneg_right n pos.le]
  unfold Level.U Level.stop Level.growing Level.process
  change _ < s.compute+s.compute ∧ s.compute+s.compute+2*s.Q+allot s/4 <
    s.compute+s.compute+allot s+9*s.Q+4*s.Q
  omega
end
end Moved.Gacs.Paper.Frontier.Residual

namespace Moved.Gacs.Paper.Frontier.Cradle.Glass.Wings
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Frontier _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Twelve
open _root_.Gacs.Paper.Frontier.Stage
set_option maxRecDepth 4400 in
set_option exponentiation.threshold 6000 in
theorem tailTime (G : Ground) {c D v : Time} (s : Level) (fine : SelfOrg.Fine G s.plan) (room : _root_.Gacs.Paper.Lift21.wideEnough ≤ s.plan.R)
    (up : v ≤ c+Carried.Gacs.Paper.Twelve.Level.high G s.next+10000000000000000000000*Carried.Gacs.Paper.Nineteen.halfRead G s)
    (lo : c+Carried.Gacs.Paper.Twelve.Level.low G s.next ≤ D) :
    v ≤ D+(WindowCost.allowance s:Time)*Carried.Gacs.Paper.Twelve.Level.high G s := by
  have cap := Residual.scaled G s fine
  have big := (by decide : 10^40 ≤ _root_.Gacs.Paper.Lift21.wideEnough).trans room
  have pos : 0 < s.next.P := (_root_.Gacs.Paper.Eleven.lengths s.plan (s.n+1)).2.2.1
  have r : 10^40*s.Q ≤ Residual.allot s := Nat.mul_le_mul_right _
    (big.trans (Nat.le_mul_of_pos_right _ pos))
  have k : Residual.allot s ≤ s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.le_mul_of_pos_left _ s.plan.positive
  have drift := mul_le_mul_of_nonneg_left (Twelve.limits G s).2.2.2.1 (show 0 ≤ (Residual.allot s:Time) from zero_le)
  have q := (stages s).1
  have n : (Residual.allot s:Time)+25*10000000000000000000000*(s.Q:Time) ≤ 25*(WindowCost.allowance s:Time) := by
    exact_mod_cast (show Residual.allot s+25*10000000000000000000000*s.Q ≤ 25*WindowCost.allowance s by
      unfold WindowCost.allowance; norm_num at r; omega)
  have charge := mul_le_mul_of_nonneg_right n (show 0 ≤ Carried.Gacs.Paper.Twelve.Level.high G s from zero_le)
  unfold Carried.Gacs.Paper.Nineteen.halfRead at up
  rify at cap up lo drift charge ⊢
  linarith only [cap,up,lo,drift,charge]
end Moved.Gacs.Paper.Frontier.Cradle.Glass.Wings

namespace Moved.Gacs.Paper.Frontier.Time19.Chase
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Eleven
theorem firstH (G : Ground) (f : Layout) : B f.R 1 ≤ Eleven.upper G f.R 1 := by
  have e := (_root_.Gacs.Paper.Eleven.period_factors f.large 0).2
  have g : 1 ≤ G.up := G.pos.trans_le G.ordered
  rw [B,B,Eleven.upper,Eleven.upper,one_mul]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ g)
  rw [e]
  exact (Nat.le_mul_of_pos_left _ (le_trans (by decide) f.large)).trans le_add_self
end Moved.Gacs.Paper.Frontier.Time19.Chase
