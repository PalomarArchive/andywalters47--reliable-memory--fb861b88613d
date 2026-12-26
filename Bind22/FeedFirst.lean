module

public import Mine.TracesTide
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

/-! The losses of a band of pitches as a set of real dates, and the first of them after any date, in the shape of the
hypothesis `first` of `Front.quiet_before`. A cell switches finitely often up to a date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {k : ℕ} {c s o : Time}

/-- A pitch of the band loses its member at o. -/
def bandLoss (e : j.RecoveryWindow) (r : Rims j.s) (o : Time) : Prop :=
  ∃ k, r.L ≤ k ∧ k < r.R ∧ ∃ c, e.falls k c o

/-- The same over the reals. -/
def lossReal (e : j.RecoveryWindow) (r : Rims j.s) (x : ℝ) : Prop := ∃ o : Time, (o:ℝ) = x ∧ e.bandLoss r o

/-- A loss is a loss counted from any earlier date. -/
theorem falls.from (h : e.falls k c o) (so : s < o) : e.falls k s o := by
  obtain ⟨sw,gone,z,_,zo,old⟩ := h
  exact ⟨sw,gone,max z s,le_max_right _ _,max_lt zo so,fun u hu => old u ⟨(le_max_left _ _).trans hu.1,hu.2⟩⟩

theorem bandLoss.falls (h : e.bandLoss r o) (so : s < o) : ∃ k, r.L ≤ k ∧ k < r.R ∧ e.falls k s o := by
  obtain ⟨k,lk,kr,c,h⟩ := h
  exact ⟨k,lk,kr,h.from so⟩

theorem falls.loss (h : e.falls k s o) (lk : r.L ≤ k) (kr : k < r.R) : e.lossReal r (o:ℝ) :=
  ⟨o,rfl,k,lk,kr,s,h⟩

/-- `first`: if the band has a loss after s and up to T, it has a first one. -/
theorem first_band_loss (e : j.RecoveryWindow) (r : Rims j.s) (T : ℝ) :
    ∀ s : ℝ, (∃ w, e.lossReal r w ∧ s < w ∧ w ≤ T) →
      ∃ w, e.lossReal r w ∧ s < w ∧ w ≤ T ∧ ∀ w', e.lossReal r w' → s < w' → w ≤ w' := by
  rintro s ⟨_,⟨o₀,rfl,l₀⟩,s₀,t₀⟩
  let t : Time := T.toNNReal
  have top : T ≤ (t:ℝ) := Real.le_coe_toNNReal T
  let L : Set Time := {o | o ≤ t ∧ e.bandLoss r o ∧ s < (o:ℝ) ∧ (o:ℝ) ≤ T}
  have fin : L.Finite := by
    refine ((Finset.Ico r.L r.R).finite_toSet.biUnion (fun k _ =>
      j.ground.regular.finite (Seventeen.baseAt j.A e.y k) t)).subset ?_
    rintro w ⟨hw,⟨k,lk,kr,c,sw,_⟩,_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lk,kr⟩)) ⟨hw,sw⟩
  obtain ⟨o,⟨_,lo,so,oT⟩,least⟩ := Set.exists_min_image L id fin ⟨o₀,real_le.mpr (t₀.trans top),l₀,s₀,t₀⟩
  refine ⟨o,⟨o,rfl,lo⟩,so,oT,?_⟩
  rintro _ ⟨o',rfl,l'⟩ s'
  by_contra! lt
  exact absurd (least o' ⟨real_le.mpr ((lt.le.trans oT).trans top),l',s',lt.le.trans oT⟩)
    (not_le.mpr (real_lt.mpr lt))

/-- The first loss in the form the physical lemmas take it. -/
theorem lossReal.least {w : ℝ} (lw : e.lossReal r w) {x : ℝ} (xw : x < w)
    (min₀ : ∀ w', e.lossReal r w' → x < w' → w ≤ w') (sx : (s:ℝ) = x) :
    ∃ o : Time, (o:ℝ) = w ∧ ∃ k, r.L ≤ k ∧ k < r.R ∧ e.falls k s o ∧
      ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → o ≤ z := by
  obtain ⟨o,rfl,l⟩ := lw
  subst sx
  obtain ⟨k,lk,kr,h⟩ := l.falls (real_lt.mpr xw)
  exact ⟨o,rfl,k,lk,kr,h,fun n z ln nr hz => real_le.mpr (min₀ _ (hz.loss ln nr) (real_lt.mp hz.after))⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
