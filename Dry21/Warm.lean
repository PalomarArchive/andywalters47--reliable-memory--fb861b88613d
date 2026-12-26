module

public import Dry21.Reset
public import Gacs.Paper.Gap15.ClockSurplus

/-! §20.2. Pay the initial observer lead. Either the first two dwells
already give an open age, or the warm reset pays for a new start. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15

theorem clockDate_shift (s : Level) (a : Time) (k n : ℕ) :
    clockDate s (clockDate s a k) n = clockDate s a (k+n) :=
  clockDate_add s a k n

theorem clockDate_le {d : Time} (h : a ≤ d) :
    clockDate s a n ≤ clockDate s d n := add_le_add_left h _

set_option exponentiation.threshold 6000 in
theorem dry_bridge_time (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) (a : Time) :
    clockDate s a (bridgeLimit s+1+bridgeLimit s) ≤ a+s.next.high := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  have p := (period_factors s.plan.large s.n).2
  change _ = _ + s.plan.R*s.Q at p
  have q := (stages s).1
  have price : bridgeLimit s+1+bridgeLimit s ≤ hiFactor s.plan.R s.n := by
    unfold bridgeLimit
    norm_num at pay
    omega
  change _ ≤ a+↑(Eleven.upper s.plan.R (s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper s.plan.R s.n),Nat.cast_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) zero_le) _

theorem warm_inside (room : Lift21.wideEnough ≤ j.s.plan.R)
    (f : funded j.s) (dry : j.clearBand o a b) (paid : clockDate j.s a (bridgeLimit j.s) ≤ b)
    (held : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t) :
    ∃ w, clockDate j.s a 56000010 ≤ w ∧ w ≤ clockDate j.s a (bridgeLimit j.s) ∧
      j.warmStart o w := by
  let c := clockDate j.s a 56000010
  have q := (stages j.s).1
  have upper : clockDate j.s c 2 ≤ clockDate j.s a (bridgeLimit j.s) := by
    unfold c
    rw [clockDate_shift]
    exact clockDate_mono _ _ (by unfold bridgeLimit; omega)
  have early : a+j.s.high ≤ c := by
    simpa only [clockDate,Nat.cast_one,one_mul,c] using
      clockDate_mono j.s a (by decide : 1 ≤ 56000010)
  by_cases low : ∀ t ∈ Set.Icc c (clockDate j.s c 2), ∀ i < j.s.Q,
      (stateRow j.r j.h o t i).age.val + 5000*j.s.Q < j.s.U
  · refine ⟨c,le_rfl,le_self_add.trans upper,?_⟩
    intro t ht
    have lim : t ≤ clockDate j.s c 2 := by simpa only [clockDate,Nat.cast_ofNat] using ht.2
    have row := held t ⟨(le_self_add.trans early).trans ht.1,lim.trans (upper.trans paid)⟩
    have near := low t ⟨ht.1,lim⟩
    constructor
    · apply j.no_straddle row
      intro i hi
      have := near i hi
      omega
    have := near (j.s.Q/2) (by omega)
    unfold openAge
    omega
  push Not at low
  obtain ⟨r,hr,i,fi,late⟩ := low
  have safe := j.dry_intact dry held (early.trans hr.1) (hr.2.trans (upper.trans paid))
  have margin : clockDate j.s r (sweepCost j.s + 8) ≤ clockDate j.s a (bridgeLimit j.s) := by
    apply le_trans (clockDate_le hr.2)
    unfold c
    rw [clockDate_shift,clockDate_shift]
    apply clockDate_mono
    unfold sweepCost splitSpan bridgeLimit
    omega
  refine ⟨_,hr.1.trans le_self_add,(clockDate_mono _ _ ?_).trans margin,
    j.dry_restart room f safe (edge_row (safe.held r ⟨le_rfl,hr.2.trans (upper.trans paid)⟩).1
      fi late) (margin.trans paid)⟩
  omega

end Stage
end
end Gacs.Paper.Frontier

