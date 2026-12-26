module

public import Gacs.Paper.S17.TipStep
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! §17.2. Real member calls and indexed glue preserve each clipped strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Restrict a protected observation in space and time. -/
theorem testedTip.sub {n : ℕ} {u : Time} (h : j.testedTip x i m a t)
    (sub : n ≤ m) (start : a ≤ u) (stop : v ≤ t) :
    j.testedTip x i n u v :=
  fun k z w l => h k (z.relax sub) w ⟨start.trans l.1,l.2.trans stop⟩

/-- For each retained interior pair, both actual members persist and
their contact history suffices to preserve glue. Neither clock can
have wrapped when forming the resulting ordinary edge. -/
theorem band_expand (f : funded j.s)
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.TipBandOn x i (m+1) w)
    (clean : j.testedTip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    ∀ w ∈ Set.Icc a t, j.TipBandOn x i m w := by
  have at' := (le_self_add.trans warm).trans bt.le
  have sur (k : ℕ) (h : tipIn j.s i m k) (w : Time) (date : w ∈ Set.Icc a t) :
      member j.A (Nineteen.place j.s x k) w ∧
        roomFor j.s m (stateRow j.r j.h x w k).age.on ∧ serene (stateRow j.r j.h x w k) := by
    rcases le_or_gt w b with l|l
    · have dw : w ∈ Set.Icc a b := ⟨date.1,l⟩
      have h' := h.relax (Nat.le_succ _)
      exact ⟨(old w dw).life k h',((old w dw).sub (Nat.le_succ _)).paid k h,(old w dw).quiet k h'⟩
    exact band_stepOn h warm old (clean.sub le_rfl le_rfl date.2)
      l (date.2.trans cost)
  have run (k : ℕ) (h : tipIn j.s i m k) : MemberRun j.A (Nineteen.place j.s x k) a t :=
    ⟨j.ground,at',fun w l => (sur k h w l).1,clean k (h.relax (Nat.le_succ _))⟩
  intro w date
  have bond (k : ℕ) (l : tipIn j.s i m k) (r : tipIn j.s i m (k+1)) :
      siblings (stateRow j.r j.h x w k) (stateRow j.r j.h x w (k+1)) true := by
    let P := fun c : Config ℤ j.L.S => siblings
      (j.A.F (c (Nineteen.place j.s x k))).toCell
      (j.A.F (c (Nineteen.place j.s x (k+1)))).toCell true
    refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ date
    intro u h prev
    rcases le_or_gt u b with ub|ub
    · exact (old _ ⟨h.1,ub⟩).edge k (l.relax (Nat.le_succ _)) (r.relax (Nat.le_succ _))
    have link := j.glue_at (r:=true) f ((run _ l).during le_rfl h.1 h.2)
      (by rw [(j.pitch_next x k).1];exact (run _ r).during le_rfl h.1 h.2)
      (warm.trans ub.le) (fun v s => by rw [(j.pitch_next x k).1];exact prev _ s)
    rw [(j.pitch_next x k).1] at link
    exact link
  refine ⟨fun k h => (sur _ h w date).1,?_,fun k h => (sur _ h w date).2.1,bond,
    fun k h => (sur _ h w date).2.2⟩
  intro k h
  have r := (run _ h).during le_rfl date.1 date.2
  exact (r.fixed (j.table f)).trans ((old _ ⟨le_rfl,le_self_add.trans warm⟩).atPitch _
    (h.relax (Nat.le_succ _)))

end Stage

end
end Gacs.Paper.Frontier
