module

public import Cut22.Result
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

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {i m : ℕ} {v a b : Time} {r : Rims j.s}

-- Extract just the three hypotheses actually used in ReachShort.pick.
theorem end_still_of_quiet (one : 1 ≤ m) (room : m ≤ 990)
    (quiet : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (slot j v m) (slot j v (m+4)+3700*j.s.high))
    (rim : ¬j.RimLate e.y (slot j v m) (slot j v (m+4)+3700*j.s.high))
    (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (seen : e.planted r a (slot j v (m+4)+3700*j.s.high))
    (clean : j.Swept e.y r (slot j v m) (slot j v (m+4)+3700*j.s.high)) :
    e.Still r a v (m+2) ∧ e.Still r a v (m+3) := by
  have step (n l : ℕ) (hnl : n ≤ l) : slot j v n+3700*j.s.high ≤ slot j v l+3700*j.s.high :=
    add_le_add_left (slot_mono j v hnl) _
  have base : v+51190*j.s.high ≤ slot j v m := by
    refine le_trans ?_ (slot_mono j v one)
    unfold slot
    rw [add_assoc,Nat.cast_one,one_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last : slot j v (m+4)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (step (m+4) 1000 (by have := room; omega)).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have few : (e.bare r (slot j v m)).card ≤ 42 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := r.ends
    unfold delta at this
    omega
  have ready : pace j (slot j v m) (42+1) ≤ slot j v (m+2)+3700*j.s.high := by
    unfold pace slot
    rw [show v+45490*j.s.high+((m+2:ℕ):Time)*(54475*j.s.high)+3700*j.s.high =
      v+45490*j.s.high+(m:Time)*(54475*j.s.high)+112650*j.s.high by push_cast; ring,
      show (((42+1:ℕ)):Time)*(2600*j.s.high) = 111800*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have full := q.brim_full_from f init big shape last seen base few
    (ready.trans (step _ _ (by omega))) quiet clean rim
  have still (n : ℕ) (lo : m+2 ≤ n) (hi : n ≤ m+3) : e.Still r a v n := by
    refine ⟨fun k g u hu => seen k g u ⟨hu.1,hu.2.trans (step _ _ (by omega))⟩,fun k lk kr bad =>
      quiet k lk kr (fell_mono ((slot_mono j v (by omega)).trans le_self_add) (step _ _ (by omega)) bad),?_⟩
    rintro ⟨k,_,kr,gone,_⟩
    exact gone (full _ ⟨ready.trans (step _ _ lo),step _ _ (by omega)⟩ k (kr.trans_le r.inside))
  exact ⟨still (m+2) le_rfl (by omega),still (m+3) (by omega) le_rfl⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/- True end of length ≤21. After the pulse and the offer obligations,
a dark history has an actual loss. No quiet period or prior full row assumed. -/
set_option maxHeartbeats 2200000 in
theorem short_lit_of_no_late {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i : ℕ} {v a b : Time} {r r' : Rims j.s} (rem : e.Remaining i v a b r)
    (shape : e.Verge r') (tip : r'.L = 0 ∨ r'.R = j.s.Q)
    (pulse : e.EndPulse r' (slot j v 1) (slot j v 5+3700*j.s.high))
    (rim : ¬j.RimLate e.y (slot j v 1) (slot j v 5+3700*j.s.high))
    (bill : ¬Spread.late e v) : e.lit v := by
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  have out := brink_planted q f init big shape.clear (by
    have short := shape.short
    unfold Rims.length at short
    omega)
  have seen := still_outside out (n:=4) (by decide)
  have base : v+51190*j.s.high ≤ slot j v 1 := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,Nat.cast_one,one_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start (c : Time) (small : c ≤ 51190) : v+c*j.s.high ≤ slot j v 1 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right small zero_le) _).trans base
  have cap : slot j v 5+3700*j.s.high ≤ Spread.last j v := by
    have final₀ : Spread.last j v = v+57656633*j.s.high := by
      unfold Spread.last Spread.finish Slow.date
      rw [Spread.beginAt]
      push_cast
      ring
    rw [final₀]
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((5:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+321565*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last := cap.trans (Spread.deadline j v)
  have heart := q.heart_of_pulse f init big rem.hitSite shape.short shape.clear
    (start _ (by norm_num)) last seen pulse
  have close := q.near_of_heart f init big rem.hitSite shape.short shape.clear
    (start _ (by norm_num)) last seen heart
  have clear := q.near_end_clear_side f init big shape.short len shape.clear (start _ (by norm_num)) last seen close
  have clean := q.near_swept f shape.short shape.clear (start _ (by norm_num)) last seen clear
  have quiet : ∀ k, r'.L ≤ k → k < r'.R → ¬fell j e.y k (slot j v 1) (slot j v 5+3700*j.s.high) := by
    rintro k lk kr ⟨w,h,sw,gone,y,fy,yw,run⟩
    have old := run y ⟨le_rfl,yw⟩
    have seat := q.swept_aligned f clean lk kr (start _ (by norm_num)) last ⟨fy,yw.le.trans h.2⟩ old
    exact bill ⟨k,kr.trans_le r'.inside,y,⟨by rw [Spread.beginAt]; exact base.trans fy,
      yw.le.trans (h.2.trans cap)⟩,⟨old,seat⟩,w,⟨yw,h.2.trans cap⟩,sw,gone,run⟩
  have still := (end_still_of_quiet (m:=1) (by decide) (by decide) quiet rim q f init big
    ⟨shape.near,shape.clear⟩ seen clean).1
  have lo : slot j v 1 ≤ slot j v 3+3700*j.s.high := (slot_mono j v (by decide)).trans le_self_add
  have hi : slot j v 4+3700*j.s.high ≤ slot j v 5+3700*j.s.high := add_le_add_left (slot_mono j v (by decide)) _
  obtain ⟨_,held⟩ := held_of_pulse init rem shape (n:=3) (by decide) still
    (fun t ht => pulse t ⟨lo.trans ht.1,ht.2.trans hi⟩) (fun h => rim (h.wider lo hi))
  have turned := held.brink_turned q f shape.clear len shape.short (by decide)
  obtain ⟨later,stop⟩ := near_dates (j:=j) (r:=r') v (n:=3) (by decide)
  exact held.end_lit q f shape.clear len shape.short tip later stop turned

end
end Gacs.Paper.Frontier.GTargets
