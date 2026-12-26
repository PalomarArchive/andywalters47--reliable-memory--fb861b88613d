module

public import Short22.BrinkCount
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {i : ℕ} {v a b : Time} {r : Rims j.s}

def ShortReceipt : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow) {i v a b}, e.Urgent i v a b →
    ∀ {r}, ChosenEnd e r → 1 ≤ r.length → e.planted r a (v+1500000*j.s.high) →
      j.Swept e.y r (v+51150*j.s.high) (v+1500000*j.s.high) → e.dated_end r v

theorem short_paid (receipt : ShortReceipt) (init : j.startBirth)
    (rem : e.Remaining i v a b r) (tip : nearTipL e) (edge : brink e) : e.lit v := by
  have q := rem.toUrgent
  obtain ⟨r',ch⟩ := choose_end init q tip edge
  have shape := ch.shape
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  have border : (r'.L = 0 ∧ r'.R ≤ 21) ∨ (r'.R = j.s.Q ∧ j.s.Q ≤ r'.L+21) := by
    have len' := ch.shape.short
    have end₀ := ch.endAt
    unfold Rims.length at len'
    omega
  have protectedAt := brink_planted q f init big ch.shape.clear border
  have finalDate : v+1500000*j.s.high ≤ lastDate j v := by
    rw [←dusk_last,dusk,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen : e.planted r' a (v+1500000*j.s.high) :=
    fun k o t h => protectedAt k o t ⟨h.1,h.2.trans finalDate⟩
  have first (c : Time) (small : c ≤ 51150) : v+c*j.s.high ≤ v+51150*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right small zero_le) _
  have last : v+1500000*j.s.high ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pulse := opening_pulse g j init e q ch (first _ (by norm_num)) last seen
  have heart := q.heart_of_pulse f init big rem.hitSite shape.short shape.clear
    (first _ (by norm_num)) last seen pulse
  have close := q.near_of_heart f init big rem.hitSite shape.short shape.clear
    (first _ (by norm_num)) last seen heart
  have clear := q.near_end_clear_side f init big shape.short len shape.clear (first _ (by norm_num)) last seen close
  have clean := q.near_swept f shape.short shape.clear (first _ (by norm_num)) last seen clear
  have done := receipt g j init e q ch len seen clean
  have shorter : v+1450000*j.s.high ≤ v+1500000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact q.brink_lit f init big ⟨shape.near,shape.clear⟩ ch.endAt shape.short
    (fun k o t h => seen k o t ⟨h.1,h.2.trans shorter⟩)
    (clean.shorter (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) shorter) done
end
end Gacs.Paper.Frontier.GTargets
