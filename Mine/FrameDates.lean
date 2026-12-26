module

public import Mine.LipFrame
public import Mine.WholeStart
public import Gacs.Paper.S17.ScarArea
public import Gacs.Paper.S17.PatchHit
public import Mine.SeamHue
public import Finish.RowOn
public import Finish.On.ShoulderLife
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
public import Finish.Opening

/-! The calendar of a strike for the frame: X lies 3.5 dwells before the first hit, every hit falls in
(X+3H, X+19H), and the row is ordinary, tested and unmarked up to X, also when X is before the capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {v a b t X z r : Time}

/-- The settled wait before a capture that the calendar uses, in dwells: 2814 for old marks to fade, 2 for the
warm stretch of the frame, 3.5 from X to a capture at the first hit. Only `settled_row` asks for it. -/
def calendarWait : ℕ := 2820

theorem wait_met (size : 100000000000 ≤ j.s.Q) : calendarWait ≤ settleDwells j.s := by
  unfold calendarWait settleDwells
  omega

theorem band_history (size : 100000000000 ≤ j.s.Q) : 3004*j.s.high ≤ attribSpan j.s := by
  refine le_trans ?_ (show destruction j.s ≤ attribSpan j.s from le_self_add)
  unfold destruction
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have arm : 100 ≤ armCost := by decide
  have : 3004 ≤ 6*armCost*j.s.Q := by nlinarith
  exact_mod_cast this

theorem high_pos (j : Stage p d) : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

theorem band_hit (f : funded j.s) (size : 100000000000 ≤ j.s.Q) (on : k < j.s.Q) {y : ℤ}
    (close : |y-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ)) (back : e.u < r+3004*j.s.high)
    (stop : r ≤ e.v+3*j.s.high) (bad : j.h y r ∈ j.L.L.bad) :
    hitAt j.s j.L j.h e.y e.a false y r := by
  refine ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,⟨e.past f r ?_,stop.trans e.stop⟩,bad⟩
  exact back.trans_le (add_le_add_right (band_history size) r)

/-- No hit of this strike comes before the capture. -/
theorem no_old_hit (first : e.Opening) (hit : e.impact v) {y : ℤ}
    (seen : hitAt j.s j.L j.h e.y e.a false y r) : e.u < r := by
  by_contra! old
  have near := (e.close_by hit ⟨y,seen⟩).1
  apply first.quiet y seen.1 r (old.trans le_self_add) _ seen.2.2
  refine (hit.1.trans near).trans_le ?_
  rw [Fifteen.splitT,tau,←mul_assoc]
  have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  rw [p,show p₂ = 2838 by rfl]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem early_test (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v) (on : k < j.s.Q)
    (back : e.u ≤ t+3000*j.s.high) (stop : t ≤ e.v)
    (ok : ∀ y r, hitAt j.s j.L j.h e.y e.a false y r → y ∈ Ten.I j.s.B (Nineteen.place j.s e.y k) true →
      e.impact r → t < r+4*j.s.high → r ≤ t+3*j.s.high → False) :
    guard j.M j.h (Nineteen.place j.s e.y k) t true := by
  apply Fourteen.cover
  rintro r low high ⟨y,side,bad⟩
  change t < r+4*j.s.high at low
  change r ≤ t+3*j.s.high at high
  have close : |y-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have seen := band_hit f size on close (r:=r)
    (back.trans_lt ((add_lt_add_left low _).trans_eq (by ring))) (high.trans (add_le_add_left stop _)) bad
  exact ok y r seen side ⟨no_old_hit first hit seen,y,seen⟩ low high

structure Calendar (e : j.RecoveryWindow) (v b X : Time) : Prop where
  seen : e.u ≤ X+7/2*j.s.high
  land : e.u < b → b+j.s.high ≤ X
  close : v ≤ X+19*j.s.high
  first : ∀ w, e.impact w → X+3*j.s.high < w
  last : ∀ w, e.impact w → w < X+19*j.s.high
  old : 200000000000*j.s.high ≤ X
  before : X < v

theorem Urgent.calendar (q : e.Urgent i v a b) (late : 300000000002*j.s.high < b) :
    ∃ X, Calendar e v b X := by
  let I : Set Time := {w | e.impact w}
  have hv : v ∈ I := q.hit
  let f₀ := sInf I
  have H := high_pos j
  have lo : ∀ w, e.impact w → f₀ ≤ w := fun w h => csInf_le (OrderBot.bddBelow _) h
  have up : ∀ w, e.impact w → w ≤ f₀+15*j.s.high := by
    intro w h
    by_contra! far
    have : f₀ < w-15*j.s.high := lt_tsub_iff_right.mpr far
    obtain ⟨g,hg,lt⟩ := exists_lt_of_csInf_lt ⟨v,hv⟩ this
    exact (e.close_by h hg.2).1.not_ge (lt_tsub_iff_right.mp lt).le
  have base : e.u ≤ f₀ := le_csInf ⟨v,hv⟩ (fun w h => h.1.le)
  have uv := up v q.hit
  have vf := lo v q.hit
  have bv := q.land.drySide
  have pick := q.land.choice
  have st := q.land.starts
  have big : 7/2*j.s.high ≤ f₀ := by
    rw [←NNReal.coe_le_coe]; rw [←NNReal.coe_lt_coe] at late bv H; rw [←NNReal.coe_le_coe] at uv
    push_cast at *
    linarith
  obtain ⟨X,hX⟩ : ∃ X, X+7/2*j.s.high = f₀ := ⟨_,tsub_add_cancel_of_le big⟩
  rw [←hX] at base uv vf lo up
  refine ⟨X,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
  · intro h
    have e₀ := pick.resolve_left h.ne'
    have e₁ := congrArg NNReal.toReal e₀
    rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
  · rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
  · intro w h
    have := lo w h
    rw [←NNReal.coe_le_coe] at this; rw [←NNReal.coe_lt_coe] at H ⊢; push_cast at *; linarith
  · intro w h
    have := up w h
    rw [←NNReal.coe_le_coe] at this; rw [←NNReal.coe_lt_coe] at H ⊢; push_cast at *; linarith
  · rw [←NNReal.coe_le_coe] at uv ⊢; rw [←NNReal.coe_lt_coe] at H late bv; push_cast at *; linarith
  · rw [←NNReal.coe_le_coe] at vf; rw [←NNReal.coe_lt_coe] at H ⊢; push_cast at *; linarith

/-- The capture was preceded by a settled ordinary row. -/
theorem settled_row (size : 100000000000 ≤ j.s.Q) (first : e.Opening)
    (back : e.u ≤ t+calendarWait*j.s.high) (stop : t ≤ e.u) :
    rowOn j.r j.h e.y t := by
  refine first.row t stop (back.trans (add_le_add_right ?_ _))
  unfold settleSpan
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast wait_met size

theorem Urgent.solid (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (zu : e.u ≤ z+calendarWait*j.s.high) (zx : z ≤ X) : j.SolidOn e.y z X := by
  have H := high_pos j
  have zu' : e.u ≤ z+3000*j.s.high :=
    zu.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)
  have Xv : X ≤ e.v := c.before.le.trans (le_self_add.trans q.room.le)
  have safe : j.pitchGuard e.y z X := by
    intro k on t ht
    refine early_test f q.core.size q.first q.hit on
      (zu'.trans (add_le_add_left ht.1 _)) (ht.2.trans Xv) fun y r _ _ im _ high => ?_
    exact (c.first r im).not_ge (high.trans (add_le_add_left ht.2 _))
  refine ⟨zx,safe,fun t ht => ?_⟩
  rcases le_total t e.u with h|h
  · exact settled_row q.core.size q.first (zu.trans (add_le_add_left ht.1 _)) h
  obtain ⟨w,eq⟩ := e.window_start q.first
  have wu : w ≤ e.u := le_self_add.trans eq.le
  have young : ∀ x ∈ Set.Ico e.u X, j.belowAtOn e.y i x := fun x hx =>
    (q.safeAge x ⟨hx.1,(hx.2.le.trans c.before.le).trans le_self_add⟩).below
  refine j.whole_untilOn f q.core.inner (e.first_warm q.first eq) (fun k on x hx => ?_)
    (e.first_below q.core q.first eq young) (t:=t) (b:=X) ⟨wu.trans h,ht.2⟩
  rcases le_total z x with zx|xz
  · exact safe k on x ⟨zx,hx.2⟩
  refine early_test f q.core.size q.first q.hit on
    (eq.ge.trans ((add_le_add_left hx.1 _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))
    (hx.2.trans Xv) fun y r _ _ im _ high => ?_
  exact (c.first r im).not_ge (high.trans (add_le_add_left hx.2 _))

theorem pin_paid (z : Time) : j.pinTime z Twelve.reach ≤ z+2814*j.s.high := by
  change z + (((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ _
  refine add_le_add_right (le_of_eq ?_) _
  unfold tau
  norm_num
  ring

/-- From 2 dwells before X on, the row is ordinary, in place, unmarked. -/
theorem Urgent.old_row (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (date : X ≤ t+2*j.s.high) (stop : t ≤ X) :
    rowOn j.r j.h e.y t ∧ ∀ k, Stage.inside j.s k Twelve.reach →
      (stateRow j.r j.h e.y t k).frozen.val = 0 := by
  have H := high_pos j
  let z := e.u-calendarWait*j.s.high
  have zu : e.u ≤ z+calendarWait*j.s.high := le_tsub_add
  have seen := c.seen
  have old := c.old
  have paid : z+2814*j.s.high ≤ t := by
    rcases le_total (calendarWait*j.s.high) e.u with h|h
    · have eq : z+calendarWait*j.s.high = e.u := tsub_add_cancel_of_le h
      have eq := congrArg NNReal.toReal eq
      unfold calendarWait at eq
      rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
    have eq : z = 0 := tsub_eq_zero_of_le h
    rw [eq]
    rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
  have zt : z ≤ t := le_self_add.trans paid
  have s := q.solid f c zu (zt.trans stop)
  have s' : j.SolidOn e.y z t := ⟨zt,fun k on w hw => s.guard k on w ⟨hw.1,hw.2.trans stop⟩,
    fun w hw => s.row w ⟨hw.1,hw.2.trans stop⟩⟩
  exact ⟨s'.row t ⟨zt,le_rfl⟩,fun k on => s'.thawed on ((pin_paid z).trans paid)⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
