module

public import Harbor23.StepRoot

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

theorem clock_floor (s : Level) : 132*((s.U:Time)*s.high) ≤ s.next.high := by
  have h : 132*s.U ≤ hiFactor s.plan.R s.n := by
    rw [(period_factors s.plan.large s.n).2,Twelve.elapsed]
    exact le_self_add
  change _ ≤ (Eleven.upper s.plan.R (s.n+1):Time)
  rw [Eleven.upper,mul_comm (Eleven.upper _ _),Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

theorem vastEnd (s : Level) (r : Lift21.wideEnough ≤ s.plan.R) :
    s.process+200000000000000*s.Q ≤ s.U := by
  have pos : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  have pay := Nat.mul_le_mul_right s.Q
    (((by decide : 200000000000000 ≤ Lift21.wideEnough).trans r).trans (Nat.le_mul_of_pos_right _ pos))
  exact (Nat.add_le_add_left pay s.process).trans (le_self_add.trans le_self_add)

theorem highEntry {s : Level} {r v : Time} {k : ℕ}
    (room : Lift21.wideEnough ≤ s.plan.R)
    (old : s.next.high ≤ v) (near : v ≤ w+10000000*halfRead s)
    (when₀ : r+267*s.high=w) (age₀ : s.U-1 ≤ k+(15000000*s.Q+801)) :
    ∃ l, priorPhase s l r k ∧
      l+2*halfRead s+(s.process:Time)*(s.low/4)+3000000000000*halfRead s ≤ w ∧
      l+4000000000000*halfRead s ≤ w := by
  let n := s.process+100000000000000*s.Q
  have cap := vastEnd s room
  have q := (stages s).1
  have bound : n+1 ≤ k := by unfold n;omega
  have positive := (limits s).2.2.1
  have h := (limits s).2.2.2.1
  have lim := (limits s).2.2.2.2
  have tick : s.high ≤ halfRead s :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ s.Q by omega))
  have span : 200000000000000*halfRead s ≤ (s.U:Time)*s.high := by
    unfold halfRead;rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 200000000000000*s.Q ≤ s.U by omega)) zero_le
  have fit : (n:Time) * (s.low/4) ≤ r := by
    have upper := (clock_floor s).trans old
    have small : (n:Time)*(s.low/4) ≤ (s.U:Time)*s.high := by
      exact mul_le_mul (by exact_mod_cast (show n ≤ s.U by unfold n;omega))
        ((div_le_self zero_le (by norm_num)).trans h) zero_le zero_le
    rify at upper near when₀ small span tick positive h ⊢
    linarith only [upper,near,when₀,small,span,tick,positive,h]
  obtain ⟨l,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  refine ⟨l,?_,?_⟩
  · unfold priorPhase
    rw [eq,add_assoc,←one_mul (s.low/4)] -- use n+1 paid calls
    convert add_le_add_right (mul_le_mul_of_nonneg_right
      (show ((n+1:ℕ):Time) ≤ (k:Time) by exact_mod_cast bound)
      (show 0 ≤ s.low/4 from zero_le)) l using 1
    all_goals push_cast;ring
  have price : l+(s.process:Time)*(s.low/4)+5000000000000*halfRead s ≤ w := by
    have mul := mul_le_mul_of_nonneg_left lim (show (0:Time) ≤ s.Q from zero_le)
    unfold n at eq
    push_cast at eq
    unfold halfRead
    have pr : (0:Time) ≤ s.Q*s.high := zero_le
    rify at eq mul when₀ positive h pr ⊢
    linarith only [eq,mul,when₀,positive,h,pr]
  constructor
  · rify at price ⊢;linarith only [price,NNReal.coe_nonneg (halfRead s)]
  have gap : 0 ≤ (s.process:Time)*(s.low/4) := zero_le
  rify at price gap ⊢;linarith only [price,gap,NNReal.coe_nonneg (halfRead s)]

end
end Gacs.Paper.Frontier.Cradle.Glass
