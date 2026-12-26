module

public import Gacs.Paper.Frontier.ReceiptCoilLateTime

/-! §16.4. Charge 1360 Q dwells for the inward sweep and at most 1000 Q for six widths of age lag, outward radius and counter on retained dependencies. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

namespace SpanRear
variable {l h : Time} (r : SpanRear j o a b i n w k l h)
include r

theorem stable (top : depthTime j.s l (2*j.s.Q)+2*j.s.high ≤ h) :
    j.EarlyStrip o (depthTime j.s l (2*j.s.Q)) h i := by
  have atL := r.body.stable (r.late.trans (le_self_add.trans r.lag)) (top.trans r.last)
  exact ⟨atL.fund,atL.inside,
    fun z g t e u => atL.dry z g t e (u.trans (add_le_add_left r.last _)),
    fun n good t v => atL.safe n good t ⟨v.1,v.2.trans r.last⟩,
    fun t v _ => r.body.rows t ⟨le_self_add.trans (r.late.trans (le_self_add.trans
      (r.lag.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans v.1)))))),v.2.trans r.last⟩,
    fun t v => atL.low t ⟨v.1,v.2.trans_le r.last⟩,atL.init⟩

theorem prefixKept :
    EarlyStrip.startKept (j.kept o k l) j o (depthTime j.s l (2*j.s.Q)) h
      (l+2360*(j.s.Q:Time)*j.s.high+
       (((j.s.U-(stateRow j.r j.h o w n).age.val)*132:ℕ):Time)*j.s.high) := by
  intro x v kept lo start hi now
  have z := r.prior lo hi kept now.1
  have first := start.trans (deepPrice j.s l)
  have bound : reserve j.s (age j.r j.h ⟨x,v⟩ 0) (radius j.r j.h ⟨x,v⟩) (j.calls x v) ≤
      1000*j.s.Q+(j.s.U-(stateRow j.r j.h o w n).age.val)*132 := by
    simp only [age,zero_mul,add_zero,reserve]
    have count : j.calls x v ≤ 133 := (march_range (j.data x v).marchWait).2
    have q := (stages j.s).1
    omega
  have mul := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr bound)
    (zero_le : (0:Time) ≤ j.s.high)
  refine (add_le_add first mul).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_mul (m:=1000),Nat.cast_ofNat]
  ring

end SpanRear

end
end Gacs.Paper.Frontier.Stage
