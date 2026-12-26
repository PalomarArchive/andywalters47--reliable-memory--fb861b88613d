module

public import Gacs.Paper.S17.ScarAll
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

/-! `after_clearance` from v+45327H on instead of v+51190H: the proof of the library, walking 85 pitches
instead of 96. Needed for the 5632 dwells before `dawn`. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section
open Fifteen (Scene Ground)
open Fifteen
variable {s : Level} {S D : Type}
namespace Locus
theorem choose_side_early (A : Scene s S D) (x : ℤ) (t : Time)
    (wide : 200 ≤ s.Q) :
    ∃ j, Approach A (Twelve.colony x (atCell A ⟨x,t⟩).toHead)
      x ((ray s x j).place 85) t j 85 := by
  have inner : innerAddr s (Locus.residue A x t) := (located x _).1
  unfold innerAddr at inner
  by_cases h : Locus.residue A x t+85 < s.Q
  · exact ⟨true,rfl,rfl,by simp only [innerAddr,sign,ite_true,mul_one];omega⟩
  exact ⟨false,rfl,rfl,by simp only [innerAddr,sign,Bool.false_eq_true,ite_false,mul_neg_one];omega⟩

end Locus
end
end Gacs.Paper.Seventeen
namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}
open Seventeen.Locus
namespace RecoveryWindow.Urgent
section
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
include q f dates on
set_option maxRecDepth 4096 in
theorem displaced_early (bad : ¬Quiet j.s j.L j.h (Nineteen.place j.s e.y k) u
      (v+60000000*j.s.high))
    (date : t ∈ Set.Icc (v+45327*j.s.high) (v+60000000*j.s.high))
    (stock : Mature (atCell j.A ⟨Nineteen.place j.s e.y k,t⟩) 6463) :
    ∃ y o r w, Approach j.A o (Nineteen.place j.s e.y k) y t r 85 ∧
      v+22*j.s.high ≤ w ∧ w ≤ t ∧ Quiet j.s j.L j.h y u (v+60000000*j.s.high) ∧
      Mature (atCell j.A ⟨y,w⟩) (15000000*j.s.Q) ∧
      Twelve.colony y (atCell j.A ⟨y,w⟩).toHead = o := by
  have large := q.core.size
  let x := Nineteen.place j.s e.y k
  obtain ⟨r,h⟩ := choose_side_early j.A x t (show 200 ≤ j.s.Q by omega)
  let y := (Locus.ray j.s x r).place 85
  have away : |y-x|=85*(j.s.B:ℤ) := by simpa using ray_distance j.s x r 85
  have margin : 25*|y-x| ≤ (j.s.next.B:ℤ) := by
    rw [away,←mul_assoc,(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have quiet := q.far_band f dates on bad (x:=y) (by
    rw [show Nineteen.place j.s e.y k=x from rfl,away]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (margin.trans (by omega))
  have after (z : ℤ) (m : 25*|z-y| ≤ (j.s.next.B:ℤ)) :
      Quiet j.s j.L j.h z (v+20*j.s.high) (v+60000000*j.s.high) := by
    apply q.after_band f dates on
    change 25*|z-x| ≤ _
    rw [abs_eq_max_neg] at margin m ⊢
    omega
  have warm : 2*j.s.high ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have span : v+60000000*j.s.high ≤ v+20*j.s.high+reachSpan j.s := by
    have paid : u ≤ v := (le_self_add.trans (le_self_add.trans dates.stop)).trans q.land.drySide.le
    exact dates.bound.trans (add_le_add_left (paid.trans le_self_add) _)
  have early : v+20*j.s.high+j.s.high < v+22*j.s.high := by
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      (j.M.P.pos.trans_le j.M.P.ordered)) _
  have wait : v+22*j.s.high+oldLag j.s 85 ≤ t := by
    rw [show v+22*j.s.high+oldLag j.s 85=v+45327*j.s.high by unfold oldLag;push_cast;ring]
    exact date.1
  have limit : 6463+1203*85 ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  obtain ⟨w,⟨d₀,d₁⟩,prev,base⟩ := h.stock_endpoint (j.protocol f).table j.orders
    (realClock j) (actualPurge j)
    (fun z m => j.quiet_column (after z m) warm)
    (fun z m v' g => j.quiet_see (after z m) warm g.1 g.2) span
    (show 25*85 ≤ j.s.Q by omega) stock limit early wait date.2
  refine ⟨y,_,r,w,h,d₀,d₁,quiet,⟨prev.live,prev.former,?_⟩,base⟩
  exact prev.age.trans (Nat.add_le_add_left (by omega) _)
end
variable {e : j.RecoveryWindow} in
/-- An 85-step walk off the body pitches starts within 85 of an end. -/
theorem outer_side_early {o y : ℤ} {r : Bool}
    (on : k < j.s.Q) (h : Approach j.A o (Nineteen.place j.s e.y k) y t r 85)
    (miss : ∀ l < j.s.Q, y ≠ Nineteen.place j.s e.y l) :
    o ≠ e.y ∧ Outer j.s e.y (Nineteen.place j.s e.y k) (!r) := by
  let g := (k:ℤ)+85*sign r
  have eq : y=e.y+g*j.s.B := by
    unfold g
    rw [h.reach,Nineteen.place]
    ring
  have outside : ¬innerAddr j.s g := by
    intro fit
    apply miss g.toNat (by have := fit.2; omega)
    rwa [Nineteen.place,Int.toNat_of_nonneg fit.1]
  constructor
  · intro same
    have now := h.base
    change Nineteen.place j.s e.y k-Locus.residue j.A (Nineteen.place j.s e.y k) t*j.s.B=o at now
    rw [same] at now
    unfold Nineteen.place at now
    have agree : Locus.residue j.A (Nineteen.place j.s e.y k) t = (k:ℤ) := by
      apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by exact_mod_cast (limits j.s).2.1.ne')
      unfold Nineteen.place
      omega
    apply outside
    have inside := h.inner
    rw [agree] at inside
    exact inside
  intro l cost
  have size := reach_modulus j.s
  refine ⟨(k:ℤ)+(l:ℤ)*sign (!r),?_,?_,?_⟩
  · unfold Locus.ray Nineteen.place
    simp only
    ring
  all_goals
    unfold g at outside
    cases r <;> simp only [sign,innerAddr,center,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] at outside ⊢ <;> omega
section
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
include q f dates on
set_option maxRecDepth 4096 in
theorem reverse_gap_early {o y : ℤ} {r : Bool}
    (route : Approach j.A o (Nineteen.place j.s e.y k) y t r 85)
    (different : o ≠ e.y)
    (clear : Quiet j.s j.L j.h y u (v+60000000*j.s.high))
    (stock : Mature (atCell j.A ⟨y,w⟩) (15000000*j.s.Q))
    (base : Twelve.colony y (atCell j.A ⟨y,w⟩).toHead = o)
    (past : b ≤ w) (last : w ≤ v+60000000*j.s.high)
    {z : Time} (date : u+j.s.high < z) (early : z ≤ u+100000000000*j.s.high) :
    ¬atIndex j.r j.h e.y k z := by
  have late := early.trans dates.room
  have paid := (le_self_add.trans dates.stop).trans past
  obtain ⟨m,g,h,c⟩ := j.quiet_back f (clear.inside le_rfl last) dates.begun
    (last.trans dates.bound) stock base (date.trans_le late) paid
  have back := route.returning c
  have width := q.core.size
  have limit : m+1203*85 ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have bill : z + oldLag j.s 85 ≤ inspectEnd j.s u := by
    apply (add_le_add_left early _).trans
    unfold inspectEnd oldLag
    push_cast
    rw [add_assoc,←mul_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨_,eq⟩ := back.occupies (j.protocol f).table j.orders
    (realClock j) (actualPurge j)
    (fun _ g => j.quiet_column (q.before_band f dates on g) dates.begun)
    (fun _ g _ d => j.quiet_see (q.before_band f dates on g) dates.begun d.1 d.2)
    (paid.trans (last.trans dates.bound)) (show 25*85 ≤ j.s.Q by omega)
    h limit date bill le_rfl
  rintro ⟨_,index⟩
  change Twelve.index (atCell j.A ⟨Nineteen.place j.s e.y k,z⟩).toHead = (k:ℤ) at index
  change Nineteen.place j.s e.y k-
    Twelve.index (atCell j.A ⟨Nineteen.place j.s e.y k,z⟩).toHead*j.s.B=o at eq
  apply different
  rw [←eq,index,Nineteen.place]
  ring
end
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
include q f init big
set_option maxRecDepth 4096 in
theorem after_early (on : k < j.s.Q)
    (date : t ∈ Set.Icc (v+45327*j.s.high) (v+60000000*j.s.high))
    (other : ¬member j.A (Seventeen.baseAt j.A e.y k) t)
    (live : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind.live) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val + 6463 < j.s.U-1 := by
  by_contra! old
  obtain ⟨u,dates⟩ := q.paid_dates f init big
  have stock : Mature (atCell j.A ⟨Nineteen.place j.s e.y k,t⟩) 6463 :=
    ⟨live,other,old⟩
  by_cases clear : Quiet j.s j.L j.h (Nineteen.place j.s e.y k) u (v+60000000*j.s.high)
  · have width : 6463 ≤ 15000000*j.s.Q := by have := q.core.size; omega
    exact q.displaced_outside f dates clear ⟨live,other,stock.age.trans (Nat.add_le_add_left width _)⟩
      ((q.land.drySide.le.trans le_self_add).trans date.1) date.2 on rfl
  obtain ⟨y,o,r,w,route,late,last,quiet,aged,origin⟩ :=
    q.displaced_early f dates on clear date stock
  have earlier : b ≤ w := q.land.drySide.le.trans (le_self_add.trans late)
  have stamp := last.trans date.2
  have outside := fun l => q.displaced_outside f dates quiet aged earlier stamp (k:=l)
  obtain ⟨diff,edge⟩ := outer_side_early on route outside
  obtain ⟨z,early,win,present⟩ := paid_presence f (q.inspection f dates on edge clear)
  exact q.reverse_gap_early f dates on route diff quiet aged origin earlier stamp early win present

end RecoveryWindow.Urgent
end Stage
end
end Gacs.Paper.Frontier
