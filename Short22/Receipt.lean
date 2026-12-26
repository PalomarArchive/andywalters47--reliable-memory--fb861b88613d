module

public import Short22.BrinkGate
public import Short22.AgeCloseA
public import Short22.Charge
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

/-! A loss at a short end pays a dated first loss at that end.
The physical-read reduction is adapted from relay5975 EarlyFeedC. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (Td : T ≤ dusk j v)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : e.centreUnretired r v g T)

include q Td gd old in
/-- The first loss of a pitch that stood since dawn is a loss in the sense of the wall files. -/
theorem Urgent.lost_original (lk : r.L ≤ k) (kr : k < r.R) (gw : g < o) (oT : o ≤ T) (orig : e.original v k o) :
    ∃ t, e.CentreLoss r v T k t o := by
  have hw : o ≤ v+60000000*j.s.high := oT.trans (Td.trans (dusk_room j v))
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨dw,sw,gone,all⟩ := orig
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add hw
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have safe := rows k on
  rw [ps] at safe
  obtain ⟨t,act,mem⟩ := outgoing dw (safe.check (.inl rfl) ((dawn_late j v).trans dw.le) le_rfl) sw all
  have start : dawn j v ≤ t := le_of_add_le_add_right (a:=j.s.high) (gd.trans (gw.le.trans act.short.le))
  exact ⟨t,lk,kr,act,mem,gone,start,oT,old k t o lk kr gw oT ⟨dw,sw,gone,all⟩ act⟩

include q f init big Td calm gd old in
/-- Every loss of a band pitch after g is a loss in the sense of the wall files. -/
theorem Urgent.lost_of_falls (lk : r.L ≤ k) (kr : k < r.R) (gw : g < o) (oT : o ≤ T)
    (bad : e.falls k (dawn j v) o) : ∃ t : Time, e.CentreLost r v T g (k:ℤ) (t:ℝ) (o:ℝ) := by
  by_cases orig : e.original v k o
  · obtain ⟨t,h⟩ := q.lost_original Td gd old lk kr gw oT orig
    exact ⟨t,k,t,o,rfl,rfl,rfl,h,gw⟩
  obtain ⟨a',t,h⟩ := q.refill_of_fall f init big kr (oT.trans (Td.trans (dusk_room j v))) bad orig
  exact ⟨t,k,t,o,rfl,rfl,rfl,wall_refill_loss calm lk kr oT h,gw⟩
end

/-- At either end, alignment puts every surviving original strictly off the centre. -/
theorem Urgent.end_no_retire (q : e.Urgent i v c b) (f : funded j.s) (big : 400000000 ≤ p.plan.R)
    (clear : e.nearClear r) (seen : e.planted r c (dusk j v)) (Td : T ≤ dusk j v)
    (clean : j.Swept e.y r (eve j v) T) (gd : dawn j v+j.s.high ≤ g)
    (thin : r.R ≤ r.L+21) (edge : r.L = 0 ∨ r.R = j.s.Q) : e.centreUnretired r v g T := by
  intro k t w kl kr gw wT org act bad
  have dt : dawn j v ≤ t := le_of_add_le_add_right (a:=j.s.high) (gd.trans (gw.le.trans act.short.le))
  have st := q.wall_addr f clear seen Td clean (kr.trans_le r.inside) ((eve_dawn j v).trans dt)
    (act.before.le.trans wT) (org.2.2.2 t ⟨dt,act.before⟩)
  have place := st.symm.trans
    (congrArg (fun c => c.addr.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).symm
  have seat : Control.midway j.s (k:ℤ) := by
    rw [place]
    rcases bad.2.2 with h|h
    · exact .inl h
    exact h.2.2.1
  have size : 1000 ≤ j.s.Q := le_trans (by norm_num) (Stage.settled_width j big)
  unfold Control.midway center at seat
  rcases edge with h|h <;> omega

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Specialize the two physical time bounds on the original 27-slot calendar. -/
theorem short_receipt : ShortReceipt := by
  intro g j init e i v a b q r ch len _plant clean
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have edge := ch.endAt
  have clear := ch.shape.clear
  have thin : r.R ≤ r.L+21 := by
    have h := ch.shape.short
    unfold Rims.length at h
    omega
  have width : r.L < r.R := by unfold Rims.length at len; omega
  have size : 1000 ≤ j.s.Q := le_trans (by norm_num) (Stage.settled_width j big)
  have border : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21) := by omega
  have full := brink_planted q f init big clear border
  have dl : dusk j v ≤ lastDate j v := by rw [←dusk_last]; exact le_self_add
  have seen : e.planted r a (dusk j v) := fun k o t h => full k o t ⟨h.1,h.2.trans dl⟩
  let T := v+1500000*j.s.high
  let E := v+1499960*j.s.high
  let G := dawn j v+j.s.high
  let P := v+51334*j.s.high
  let S := v+76534*j.s.high
  change j.Swept e.y r (eve j v) T at clean
  have Td : T ≤ dusk j v := by unfold T dusk; exact stride (by norm_num) _
  have gs : G+133*j.s.high ≤ P := le_of_eq (by unfold G P dawn; ring)
  have eq : S = P+25200*j.s.high := by unfold S P; ring
  have ET : E+40*j.s.high ≤ T := le_of_eq (by unfold E T; ring)
  have calm : ∀ {k a' t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a' t w, h.unforged := by
    intro k a' t w lk kr hw h
    rcases edge with l|rr
    · exact Urgent.calm_left hit_twelve q f init big clear seen Td clean l (by omega) (by omega) lk kr hw h
    exact Urgent.calm_right hit_twelve q f init big clear seen Td clean rr width (by omega) (by omega) lk kr hw h
  have old := q.end_no_retire f big clear seen Td clean (g:=G) le_rfl thin edge
  intro k w lk kr upper bad
  have early : S+6200*j.s.high < w := by
    rw [show S+6200*j.s.high = v+82734*j.s.high by unfold S; ring]
    exact bad.after
  have low : G < w := by
    have ls : G ≤ S := (le_self_add.trans gs).trans (eq ▸ le_self_add)
    exact (ls.trans le_self_add).trans_lt early
  have wT : w ≤ T := upper.trans (stride (by norm_num) _)
  have dawn_le : dawn j v ≤ v+82734*j.s.high := stride (by norm_num) _
  obtain ⟨t,loss⟩ := q.lost_of_falls f init big Td calm (g:=G) le_rfl old lk kr low wT (bad.back dawn_le)
  have room : w+11431*j.s.high ≤ E := by
    refine (add_le_add_left upper _).trans ?_
    unfold E
    rw [add_assoc,←add_mul]
    exact stride (by norm_num) _
  obtain ⟨m,t',w',⟨y,z,o,rfl,rfl,rfl,h,-⟩,paid,stay,l,h'⟩ :=
    q.charge_brink f init big clear seen Td clean calm (g:=G) le_rfl old (lends_of_rule g j)
      gs eq ET thin edge loss (by exact_mod_cast early) (by exact_mod_cast room)
  refine ⟨y,o,h.lo,h.hi,by exact_mod_cast paid,⟨h.gone,?_⟩,by exact_mod_cast l,by exact_mod_cast h'⟩
  intro u hu
  exact (wmem_iff (h.hi.trans_le r.inside)).mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))

end
end Gacs.Paper.Frontier.GTargets
