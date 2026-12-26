module

public import Ports.Rate
public import Ports.Rise

/-! CLAUDE_1, 24 December 2026. §§17.2, 19.4, 19.5. The half period after a capture on a clean band: the row is whole
throughout, and after a short lead every cell of it passes the age gate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b c d h t w A E T : Time} {i k M : ℕ}

/-- The ages in which a row does not pass the gate, up to colony widths. -/
def blindAges (s : Level) : ℕ := s.plan.R*s.next.P*s.Q+Uniform.Live.margin s

/-- The same in upper dwells. -/
def arc (s : Level) : Time := (blindAges s:Time)*s.high

/-- Every cell passes the age gate. -/
def Ready (j : MachineStage g) (o : ℤ) (t : Time) : Prop :=
  members j.r j.h o t ∧ ∀ i < j.s.Q, Uniform.Live.safe j.s (some (stateRow j.r j.h o t i).age.val) = true

theorem shares (j : MachineStage g) :
    10000000000000000000000000000000000000000*j.s.Q ≤ blindAges j.s ∧
    10000000000000*blindAges j.s ≤ j.s.process ∧
    j.s.process+j.s.plan.R*j.s.next.P*j.s.Q+13*j.s.Q = j.s.U ∧ 20000000000000*j.s.Q ≤ Uniform.Live.margin j.s := by
  have hi : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans
      (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have R := hi.trans (Nat.le_mul_of_pos_right _ p)
  have h := Nat.mul_le_mul_right j.s.Q R
  have K : 70368744177664 ≤ j.s.plan.K :=
    (by decide : 70368744177664 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have one := Nat.mul_le_mul_right (j.s.plan.R*j.s.next.P*j.s.Q) K
  have two := Nat.mul_le_mul_right (j.s.plan.K*j.s.Q) R
  have m := Nat.mul_le_mul_right j.s.Q K
  have e : j.s.compute = j.s.plan.K*(j.s.plan.R*j.s.next.P*j.s.Q) := by unfold Level.compute; ring
  have e' : j.s.plan.R*j.s.next.P*(j.s.plan.K*j.s.Q) = j.s.plan.K*(j.s.plan.R*j.s.next.P*j.s.Q) := by ring
  rw [e'] at two
  have pr : j.s.process = j.s.compute+j.s.compute := by unfold Level.process Level.compute; rfl
  unfold blindAges Uniform.Live.margin Level.U Level.stop Level.growing
  omega

/-- The next period in lower dwells, for each age. -/
theorem next_dwells (j : MachineStage g) :
    ∃ f : ℕ, j.s.next.low = (f:Time)*j.s.low ∧ f ≤ 132*j.s.U ∧ 131*j.s.U ≤ f := by
  refine ⟨Eleven.loFactor j.s.plan.R j.s.n,?_,?_⟩
  · change ((Eleven.lower j.s.plan.R (j.s.n+1):ℕ):Time) = _*((Eleven.lower j.s.plan.R j.s.n:ℕ):Time)
    rw [Eleven.lower]
    push_cast
    ring
  have b := (period_factors j.s.plan.large j.s.n).1
  rw [Twelve.elapsed] at b
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (Nat.le_mul_of_pos_right j.s.plan.R p)
  have t := (shares j).2.2.1
  change _+j.s.plan.R*j.s.Q = 132*_ at b
  omega

theorem arc_sizes (j : MachineStage g) : 1 ≤ j.s.high ∧ 100000000000000000000000000000000*j.s.high ≤ halfRead j.s ∧
    10000000000000000000000000000000000000000*halfRead j.s ≤ arc j.s ∧ 1000000000000*arc j.s ≤ j.s.next.low := by
  obtain ⟨one,half,_⟩ := sizes j
  obtain ⟨a,b,c,_⟩ := shares j
  refine ⟨one,half,?_,?_⟩
  · unfold halfRead arc
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) zero_le
  obtain ⟨f,nl,_,lo⟩ := next_dwells j
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have less : (2000000000000*blindAges j.s:ℕ) ≤ f := by omega
  have cast : 2000000000000*(blindAges j.s:Time) ≤ f := by exact_mod_cast less
  have := mul_le_mul_of_nonneg_left cast (zero_le (a:=j.s.low))
  have r2 := mul_le_mul_of_nonneg_left ratio (zero_le (a:=(blindAges j.s:Time)))
  rw [nl]
  unfold arc
  have nn := zero_le (a:=(blindAges j.s:Time)*j.s.low)
  rify at this r2 nn ⊢
  linarith only [this,r2,nn]

/-- A whole row on a clean band stays whole up to the end of its period. -/
theorem body_from (dry : j.clearBand o d T) (da : d+j.s.high ≤ a) (two : a+2*j.s.high ≤ T)
    (warm : ∀ v ∈ Set.Icc a (a+2*j.s.high), members j.r j.h o v) (young : j.openAge o (j.s.Q/2) a) :
    j.BodyStrip o a T (j.s.Q/2) ∨
      ∃ h, a < h ∧ h ≤ T ∧ j.BodyStrip o a h (j.s.Q/2) ∧ ¬j.belowAt o (j.s.Q/2) h := by
  have fund : funded j.s := affordable ((by decide : 400000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g))
  have q := (stages j.s).1
  have aT : a ≤ T := le_self_add.trans two
  have body (h : Time) (ah : a ≤ h) (hT : h ≤ T) (ok : ∀ v ∈ Set.Ico a h, j.belowAt o (j.s.Q/2) v) :
      j.BodyStrip o a h (j.s.Q/2) :=
    j.body_warm_gate fund (dry_to dry hT) da ah ⟨by omega,by omega,fun v dv s => warm v ⟨dv.1,s.le⟩,ok⟩
  by_cases last : ∃ t ∈ Set.Icc a T, ¬j.belowAt o (j.s.Q/2) t
  · obtain ⟨h,ah,hT,high,low⟩ := j.find_high young last
    exact .inr ⟨h,ah,hT,body h ah.le hT low,high⟩
  push Not at last
  exact .inl (body T aT le_rfl fun v dv => last v ⟨dv.1,dv.2.le⟩)

/-- **Half a period after a capture.** -/
theorem after_capture (cap : captures j.r j.h o c) (dry : j.clearBand o d T) (ac : a+900000000000*j.s.high = c)
    (da : d+j.s.high ≤ a) (cT : c ≤ T) (near : 2*T ≤ 2*c+j.s.next.low) : j.BodyStrip o a T (j.s.Q/2) := by
  have wide := Debit.broadWidth j
  have big := large j
  obtain ⟨one,_⟩ := sizes j
  have full : settleSpan j.s = 900000000000*j.s.high := settle_full j.s (by omega)
  have calm : ∀ v, a ≤ v → v ≤ c → members j.r j.h o v ∧ lowRow j.r j.h o v := by
    obtain ⟨_,_,_,_,_,_,_,_,settled⟩ := cap
    intro v lo hi
    exact settled v hi (by rw [full,←ac]; exact add_le_add_left lo _)
  have a2 : a+2*j.s.high ≤ c := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ac.le
  have low := (calm a le_rfl (le_self_add.trans a2)).2
  change 4*(stateRow j.r j.h o a (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  rcases body_from dry da (a2.trans cT) (fun v dv => (calm v dv.1 (dv.2.trans a2)).1)
    (by unfold openAge; omega) with h|⟨h,ah,hT,body,high⟩
  · exact h
  exfalso
  unfold belowAt at high
  have ch : c ≤ h := by
    by_contra! lt
    have := (calm h ah.le lt.le).2
    change 4*(stateRow j.r j.h o h (j.s.Q/2)).age.val ≤ 3*j.s.Q at this
    omega
  have late : EarlyStrip.margin j a ≤ c := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ac.le
  obtain ⟨K,rise,time⟩ := body.climbs (n:=j.s.Q/2) (by omega) late ch le_rfl
  have at_c := (calm c (le_self_add.trans a2) le_rfl).2
  change 4*(stateRow j.r j.h o c (j.s.Q/2)).age.val ≤ 3*j.s.Q at at_c
  obtain ⟨f,eq,le,_⟩ := next_dwells j
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have : 2*K ≤ f := by
    have s1 : 2*((K:Time)*j.s.low) ≤ (f:Time)*j.s.low := by
      rw [←eq]
      have t1 := time.trans hT
      rify at t1 near ⊢
      linarith only [t1,near]
    rw [←mul_assoc] at s1
    exact_mod_cast le_of_mul_le_mul_right s1 pos
  omega

/-- The gate from the middle cell. -/
theorem ready_of (row : members j.r j.h o t)
    (lo : Uniform.Live.margin j.s+j.s.Q < (stateRow j.r j.h o t (j.s.Q/2)).age.val)
    (hi : (stateRow j.r j.h o t (j.s.Q/2)).age.val+Uniform.Live.margin j.s+j.s.Q ≤ j.s.process) : Ready j o t := by
  have big := large j
  have wide := Debit.broadWidth j
  refine ⟨row,fun i on => ?_⟩
  have one := pitch_distance (n:=j.s.Q) row.2.1 on _ (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  have two := pitch_distance (n:=j.s.Q) row.2.1 (by omega : j.s.Q/2 < j.s.Q) _ on (by omega) (by omega)
  simp only [Uniform.Live.safe,decide_eq_true_eq]
  omega

/-- **After a capture every cell passes the gate**, from a short lead on up to half a period. -/
theorem ready_after (cap : captures j.r j.h o c) (dry : j.clearBand o d t) (dc : d+1000000000000*j.s.high ≤ c)
    (lead : c+200*arc j.s ≤ t) (near : 2*t ≤ 2*c+j.s.next.low) : Ready j o t := by
  obtain ⟨one,half,big,_⟩ := arc_sizes j
  have wide := Debit.broadWidth j
  have L := large j
  obtain ⟨s1,s2,s3,s4⟩ := shares j
  have pos := Damage.positive j.s
  have ct : c ≤ t := le_self_add.trans lead
  let a := c-900000000000*j.s.high
  have ac : a+900000000000*j.s.high = c := tsub_add_cancel_of_le (by
    refine le_trans ?_ dc
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
  have da : d+j.s.high ≤ a := by rify at dc ac ⊢; linarith only [dc,ac,NNReal.coe_nonneg j.s.high]
  have body := after_capture cap dry ac da ct near
  have late : EarlyStrip.margin j a ≤ c := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ac.le
  have full : settleSpan j.s = 900000000000*j.s.high := settle_full j.s (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,settled⟩ := cap
  have at_c := (settled c le_rfl le_self_add).2
  change 4*(stateRow j.r j.h o c (j.s.Q/2)).age.val ≤ 3*j.s.Q at at_c
  have fund := body.fund
  have stop : stopAt j.s+shrinkAges*j.s.Q = j.s.U := by have := fund.fit; omega
  have shrink : shrinkAges = 10200000000 := rfl
  rw [shrink] at stop
  have on : j.s.Q/2 < j.s.Q := by omega
  have price := body.risen on late (by omega) (by
    unfold halfRead at big half; rify at lead big half ⊢
    have := NNReal.coe_nonneg j.s.high
    nlinarith only [lead,big,half,this,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.s.Q) this]) le_rfl
  obtain ⟨K,rise,time⟩ := body.climbs on late ct le_rfl
  refine ready_of (body.rows t ⟨le_self_add.trans (late.trans ct),le_rfl⟩) ?_ ?_
  · by_contra! small
    have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have nat : 200*blindAges j.s+132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val) ≤
        1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h o c (j.s.Q/2)).age.val) := by
      have : ((200*blindAges j.s+132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val):ℕ):Time)*j.s.high ≤
          ((1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h o c (j.s.Q/2)).age.val):ℕ):Time)*j.s.high := by
        unfold arc at lead
        push_cast at price ⊢
        rify at lead price ⊢
        nlinarith only [lead,price]
      exact_mod_cast le_of_mul_le_mul_right this H
    have mb : Uniform.Live.margin j.s ≤ blindAges j.s := by unfold blindAges; omega
    omega
  obtain ⟨f,eq,le,_⟩ := next_dwells j
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have : 2*K ≤ f := by
    have s1 : 2*((K:Time)*j.s.low) ≤ (f:Time)*j.s.low := by
      rw [←eq]
      rify at time near ⊢
      linarith only [time,near]
    rw [←mul_assoc] at s1
    exact_mod_cast le_of_mul_le_mul_right s1 pos
  have mb : Uniform.Live.margin j.s+j.s.plan.R*j.s.next.P*j.s.Q = blindAges j.s := by unfold blindAges; omega
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.after_capture
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.ready_after
