module

public import Passage22.Capture
public import Gacs.Paper.Frontier.WorkBandProtected
public import Gacs.Paper.S11.Charged
public import Gacs.Paper.S12.Timing

@[expose] public section

namespace Gacs.Paper.Frontier.Residual
open MeasureTheory Eleven Twelve
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 6000
variable (f : Layout) (n : ℕ)
def slots := 2*f.K+1
def width := 4000*slots f

theorem price :
    10000*slots f*9^n*(f.R*Q f.R n) ≤ loFactor f.R n := by
  have h : 81*9^n ≤ P f.R (n+1) := by
    rw [(Eleven.pack_eq f _).1]
    convert (Nat.pow_le_pow_left f.wide (n+1+1)) using 1
    ring
  have g : 10692*slots f*9^n*(f.R*Q f.R n) ≤ U f.R n := by
    rw [Eleven.charge]
    calc
      _ = 132 * ((slots f*f.R*(81*9^n))*Q f.R n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left
         (slots f*f.R) h).trans (Nat.le_add_right _ 13)))
  have q : 1 ≤ P f.R n := by have := (base_factors f.large n).2; omega
  have c : U f.R n = loFactor f.R n + f.R * Q f.R n := by
    unfold U loFactor
    rw [show P f.R n = (P f.R n-1)+1 from (Nat.sub_add_cancel q).symm]
    rw [Nat.add_sub_cancel]
    ring
  rw [c] at g
  have m : 0 < slots f := by unfold slots;omega
  have r := Nat.mul_le_mul_right (f.R*Q f.R n) (show 1 ≤ slots f*9^n from
    Nat.mul_pos m (pow_pos (by decide) _))
  linarith only [r,g]

theorem cap :
    9*((width f+1)*9^n - 1) * hiFactor f.R n ≤
      ((width f+1)*9^(n+1)-1)*loFactor f.R n := by
  have q : 1 ≤ P f.R n := by have := (base_factors f.large n).2; omega
  have h : hiFactor f.R n = loFactor f.R n + 2*(f.R*Q f.R n) := by
    unfold hiFactor loFactor
    rw [show P f.R n = (P f.R n-1)+1 from (Nat.sub_add_cancel q).symm,Nat.add_sub_cancel]
    ring
  rw [h,pow_succ]
  have r : 0 < 9^n := pow_pos (by decide) _
  have v : (width f+1)*(9^n*9)-1 = 9*((width f+1)*9^n-1)+8 := by
    rw [←Nat.mul_assoc]
    have pos : 0 < (width f+1)*9^n := by positivity
    omega
  rw [v,mul_add,add_mul _ 8]
  apply Nat.add_le_add_left
  calc
    _ ≤ 8 * (10000*slots f*9^n*(f.R*Q f.R n)) := by
      rw [show 9*((width f+1)*9^n-1)*(2*(f.R*Q f.R n)) =
        (18*((width f+1)*9^n-1))*(f.R*Q f.R n) by ring,← Nat.mul_assoc 8]
      apply Nat.mul_le_mul_right
      have large : 9^n ≤ slots f*9^n :=
        Nat.le_mul_of_pos_left _ (by unfold slots;omega)
      unfold width
      rw [add_mul,one_mul,mul_assoc,mul_assoc 10000]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (price f n)

theorem ratio :
    width f*upper f.R n ≤ (width f+1)*lower f.R n := by
  have p : width f*9^n*upper f.R n ≤ ((width f+1)*9^n-1)*lower f.R n := by
    induction n with
    | zero => simp [upper,lower]
    | succ n ih =>
      rw [upper,lower]
      calc
        _ = (9*hiFactor f.R n)*(width f*9^n*upper f.R n) := by ring
        _ ≤ (9*hiFactor f.R n)*(((width f+1)*9^n-1)*lower f.R n) :=
          Nat.mul_le_mul_left _ ih
        _ = 9*((width f+1)*9^n-1)*hiFactor f.R n*lower f.R n := by ring
        _ ≤ _ := by
          convert Nat.mul_le_mul_right (lower f.R n) (cap f n) using 1
          ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^n from pow_pos (by decide) _)
  convert p.trans (Nat.mul_le_mul_right (lower f.R n) (Nat.sub_le ((width f+1)*9^n) 1))
    using 1 <;> ring

variable (s : Level)
def allot := s.plan.R * s.next.P * s.Q
theorem scaled : 25*s.next.high ≤ 25*s.next.low + (allot s:Time)*s.low := by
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
    rw [Eleven.charge]
    change 132*((slots s.plan*s.plan.R*s.next.P+9+4)*s.Q) ≤ _
    unfold allot at *
    linarith only [cap]
  have c := ratio s.plan (s.n+1)
  have bill : lower s.plan.R (s.n+1) ≤ 160*slots s.plan*(allot s*lower s.plan.R s.n) := by
    rw [lower, mul_comm (lower _ _),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ small
  have k : 0 < 160*slots s.plan := by unfold slots;positivity
  have b : 25*upper s.plan.R (s.n+1) ≤ 25*lower s.plan.R (s.n+1)+allot s*lower s.plan.R s.n := by
    apply Nat.le_of_mul_le_mul_left _ k
    unfold width at c
    linarith only [c,bill]
  change 25*(↑(upper s.plan.R (s.n+1)):Time) ≤
    25*↑(lower s.plan.R (s.n+1))+(allot s:Time)*↑(lower s.plan.R s.n)
  exact_mod_cast b

/-- For any closing order, including transfers at a quarter of a dwell,
less than one quarter of the Process-to-cut gap can be spent again. -/
theorem budget {c D T : Time} (high : T ≤ c+s.next.high) (late : c+s.next.low ≤ D) :
    T < D+((allot s/4:ℕ):Time)*(s.low/4) ∧
    2*s.Q+allot s/4 < s.process ∧ s.process+2*s.Q+allot s/4 < s.U := by
  have p : 81 ≤ s.next.P := by
    change 81 ≤ P s.plan.R (s.n+1)
    rw [(Eleven.pack_eq s.plan _).1]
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
  have cost := scaled s
  have pos := (limits s).2.2.1
  constructor
  · rify at cost pos u high late n ⊢
    nlinarith only [cost,high,late,mul_pos u pos,mul_le_mul_of_nonneg_right n pos.le]
  unfold Level.U Level.stop Level.growing Level.process
  change _ < s.compute+s.compute ∧ s.compute+s.compute+2*s.Q+allot s/4 <
    s.compute+s.compute+allot s+9*s.Q+4*s.Q
  omega
end
end Gacs.Paper.Frontier.Residual

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gap15 Pending
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 6000

/-- A dry physical capture alone supplies a completed decision window on
the sender's home. Its first high date costs at least a lower dwell. -/
theorem datedWing {p : Design} {e : ℝ} (j : Stage p e) {o : ℤ} {c : Time}
    (room : Lift21.wideEnough ≤ j.s.plan.R) (cost : 3*j.s.high ≤ c)
    (stamp : captures j.r j.h o c) (dry : j.clearBand o (leadIn j.s c) (c+j.s.next.high)) :
    ∃ D, seedAt j.s c+10*j.s.high ≤ D ∧ c+j.s.next.low ≤ D ∧ D < c+j.s.next.high ∧
      WorkBand.Stretch j o (seedAt j.s c) D (j.s.Q/2) := by
  let a := leadIn j.s c
  let w := seedAt j.s c
  have start : w+2*j.s.high = c := seed_date cost
  have first : a+j.s.high = w := rfl
  have aw : a ≤ w := le_self_add
  have wc : w ≤ c := le_self_add.trans start.le
  have big := (by decide : 400000000 ≤ Lift21.wideEnough).trans room
  have long := fresh_charge big
  have q := (stages j.s).1
  have young (t : Time) (d : t ∈ Set.Icc w c) :=
    stamp.2.1 t d.2 (start.ge.trans (add_le_add_left d.1 _))
  have warm : j.warmStart o w := by
    intro t pos
    obtain ⟨row,low⟩ := young t ⟨pos.1,pos.2.trans start.le⟩
    refine ⟨row,?_⟩
    change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
    unfold openAge
    omega
  have paid : 10000000000000000000000000000000*halfRead j.s ≤ a+j.s.next.high :=
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (passage_room j.s room)).trans le_add_self
  obtain ⟨b,eq⟩ := exists_add_of_le paid
  have hi : b+10000000000000000000000000000000*halfRead j.s = a+j.s.next.high :=
    (add_comm _ _).trans eq.symm
  have fin : b ≤ c+j.s.next.high :=
    (le_self_add.trans hi.le).trans (add_le_add_left (aw.trans wc) _)
  have late : w ≤ clockDate j.s a (bridgeLimit j.s) := by
    rw [← first]
    simpa only [clockDate,Nat.cast_one,one_mul] using
      clockDate_mono j.s a (show 1 ≤ bridgeLimit j.s by unfold bridgeLimit; omega)
  obtain ⟨D,openD,endD,body,high⟩ := j.passage_high room (Gap15.affordable big)
    (fun y h t l r => dry y h t l (r.trans (add_le_add_left fin _))) hi first.le late warm
  have begin := (warm (w+j.s.high) ⟨le_self_add,by
    rw [two_mul]; exact add_le_add_right le_self_add _⟩).2
  have leaded := body.reached openD.le begin high
  have minDate := body.localize.elapsed big start leaded stamp.2.1.now.2 high
  exact ⟨D,(add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 10 ≤ lead j.s by unfold lead;omega)) zero_le)).trans leaded,minDate,(le_self_add.trans_lt endD).trans_le fin,
     body.localize,big,lowRow.opening (young w ⟨le_rfl,wc⟩).2,openD.le,high⟩

end
end Gacs.Paper.Frontier.Stage
