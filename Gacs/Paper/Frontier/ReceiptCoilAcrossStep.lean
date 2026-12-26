module

public import Gacs.Paper.Frontier.ReceiptCoilAcrossBudget

/-! §16.4. Select the last guaranteed all-live sender cutoff from the ordinary member trajectory. No prescribed integral sample time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000


theorem stepBound {s : Level} {r : Ten.Input (Control.S s)} {z : Control.D s}
    (rule : Control.Follows r z) (old : r.center.2.kind = .member)
    (now : z.kind = .member) (warm : (Control.cells r).center.frozen.val = 0) :
    z.repair.age.val ≤ r.center.2.repair.age.val + 1 := by
  rcases cold_price rule old now warm with ⟨_,⟨eq,_⟩|⟨eq,_⟩⟩|⟨same,_⟩
  · rw [eq];omega
  · rw [eq];omega
  rw [←same]
  change (march (Control.cells r) r.center.2.marchWait).1.age.val ≤
    (Control.cells r).center.age.val+1
  obtain ⟨e,k₁,k₂⟩ := Fifteen.march_amount (Control.cells r) r.center.2.marchWait
  omega

namespace BodyStrip
variable (body : j.BodyStrip o a b i) (on : n < j.s.Q)
include body on
local notation "X" => Nineteen.place j.s o n

theorem activeFor (low : a ≤ u) (span : u ≤ v) (last : v ≤ b) :
    MemberRun j.A X u v := by
  refine ⟨j.ground,span,?_,?_⟩
  · exact fun t h => ((body.rows t ⟨low.trans h.1,h.2.trans last⟩).2.2 n on).2
  · exact fun t h => body.safe n on t ⟨low.trans h.1,h.2.trans last⟩

theorem clearFor (low : EarlyStrip.margin j a ≤ u) (last : u ≤ b) :
    (j.A.F (j.h X u)).frozen.val = 0 := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have mature : a+2817*j.s.high < u :=
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (2817:Time)<2820) pos) _).trans_le low
  exact j.cold_all body.dry body.safe body.rows mature last
    (j.row_resident (body.rows u ⟨le_self_add.trans low,last⟩) on)

theorem postingEnd (low : EarlyStrip.margin j a ≤ u) (span : u ≤ b)
    (early : (stateRow j.r j.h o u n).age.val + 450*j.s.Q ≤ j.s.growing)
    (high : j.s.U ≤ (stateRow j.r j.h o b n).age.val + 2*j.s.Q) :
    ∃ v ∈ Set.Ioc u b, (stateRow j.r j.h o v n).age.val + j.s.Q = j.s.growing := by
  let P := fun z => (j.A.F z).age.val+j.s.Q < j.s.growing
  have q := (stages j.s).1
  have past : P (j.h X u) := (show (stateRow j.r j.h o u n).age.val + j.s.Q < j.s.growing by omega)
  have gone : ¬ P (j.h X b) := by
    change ¬ (stateRow j.r j.h o b n).age.val + j.s.Q < j.s.growing
    unfold Level.U Level.stop at high
    omega
  obtain ⟨m,after,done,sw,miss,rem⟩ := firstExit (x:=X) (P:=P)
    j.ground.regular.right j.ground.regular.finite span past gone
  have run := body.activeFor on (le_self_add.trans low) span le_rfl
  obtain ⟨v,call⟩ := run.read_switch after done sw
  have inside := max_lt after call.before
  have valid := Set.mem_Icc.mpr ⟨le_max_left u v,inside.le.trans done⟩
  have same := call.held _ (le_max_right u v) inside
  have member : (j.A.F (j.A.h X (max u v))).kind = .member := run.live _ valid
  have thaw : (j.A.F (j.A.h X (max u v))).frozen.val = 0 :=
    body.clearFor on (low.trans valid.1) valid.2
  have ok : (j.A.F (j.A.h X (max u v))).age.val+j.s.Q < j.s.growing :=
    rem _ valid.1 inside
  rw [same] at member thaw ok
  have step : (stateRow j.r j.h o m n).age.val ≤ (j.A.F (j.A.h X v)).age.val+1 :=
    stepBound (j.physical (atTime j.h v) X _ call.called) member
      (run.live _ ⟨after.le,done⟩) thaw
  change ¬ (stateRow j.r j.h o m n).age.val + j.s.Q < j.s.growing at miss
  exact ⟨m,⟨after,done⟩,by omega⟩
end BodyStrip


end
end Gacs.Paper.Frontier.Stage

