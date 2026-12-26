module

public import Gacs.Paper.S17.PatchExtend
public import Finish.RowOn
public import Finish.On.PatchCall

/-! CLAUDE_1, 23 December 2026. PatchExtend with the clocks read in the present window. -/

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

/-- For each retained interior pair, both actual members persist and
their contact history suffices to preserve glue. Neither clock can
have wrapped when forming the resulting ordinary edge. -/
theorem strip_expand_boundOn {cap : ℕ} (f : funded j.s) (z : inside j.s i (m+1))
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.StripOn x i (m+1) w)
    (before : ∀ k, around i m k → ∀ w ∈ Set.Icc a b,
      (stateRow j.r j.h x w k).age.on + 1 < j.s.U-1 ∧
      (stateRow j.r j.h x w k).age.on + 1 ≤ cap)
    (clean : j.cleanStrip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    ∀ w ∈ Set.Icc a t, j.StripOn x i m w ∧
      ∀ k, around i m k → (stateRow j.r j.h x w k).age.on < j.s.U-1 ∧
        (stateRow j.r j.h x w k).age.on ≤ cap := by
  have at' := (le_self_add.trans warm).trans bt.le
  have sur (k : ℕ) (h : around i m k) (w : Time) (date : w ∈ Set.Icc a t) :
      member j.A (Nineteen.place j.s x k) w ∧
        (stateRow j.r j.h x w k).age.on < j.s.U-1 ∧
        (stateRow j.r j.h x w k).age.on ≤ cap ∧ serene (stateRow j.r j.h x w k) := by
    rcases le_or_gt w b with l|l
    · have dw : w ∈ Set.Icc a b := ⟨date.1,l⟩
      have h' := h.weaken (Nat.le_succ _)
      exact ⟨(old w dw).life k h',lt_trans (Nat.lt_succ_self _)
        (before k h w dw).1,(Nat.le_succ _).trans (before k h w dw).2,(old w dw).quiet k h'⟩
    exact strip_step_boundOn z h warm old (before k h) (clean.sub le_rfl le_rfl date.2)
      l (date.2.trans cost)
  have run (k : ℕ) (h : around i m k) : MemberRun j.A (Nineteen.place j.s x k) a t :=
    ⟨j.ground,at',fun w l => (sur k h w l).1,clean k (h.weaken (Nat.le_succ _))⟩
  intro w date
  have bond (k : ℕ) (l : around i m k) (r : around i m (k+1)) :
      siblings (stateRow j.r j.h x w k) (stateRow j.r j.h x w (k+1)) true := by
    let P := fun c : Config ℤ j.L.S => siblings
      (j.A.F (c (Nineteen.place j.s x k))).toCell
      (j.A.F (c (Nineteen.place j.s x (k+1)))).toCell true
    refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ date
    intro u h prev
    rcases le_or_gt u b with ub|ub
    · exact (old _ ⟨h.1,ub⟩).edge k (l.weaken (Nat.le_succ _)) (r.weaken (Nat.le_succ _))
    have link := j.glue_at (r:=true) f ((run _ l).during le_rfl h.1 h.2)
      (by rw [(j.pitch_next x k).1];exact (run _ r).during le_rfl h.1 h.2)
      (warm.trans ub.le) (fun v s => by rw [(j.pitch_next x k).1];exact prev _ s)
    rw [(j.pitch_next x k).1] at link
    exact link
  refine ⟨⟨fun k h => (sur _ h w date).1,bond,?_,fun k h => (sur k h w date).2.2.2⟩,
    fun k h => ⟨(sur k h w date).2.1,(sur k h w date).2.2.1⟩⟩
  intro k l r
  refine common_on ?_ (sur _ l w date).2.1 (sur _ r w date).2.1
  rcases (bond k l r).2.2.1 with ordinary|cross
  · exact .inl ordinary.1
  exact .inr cross.crossing

/-- For each retained interior pair, both actual members persist and
their contact history suffices to preserve glue. Neither clock can
have wrapped when forming the resulting ordinary edge. -/
theorem strip_expandOn (f : funded j.s) (z : inside j.s i (m+1))
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.StripOn x i (m+1) w)
    (before : ∀ w ∈ Set.Icc a b, j.belowAtOn x i w)
    (clean : j.cleanStrip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    ∀ w ∈ Set.Icc a t, j.StripOn x i m w ∧
      (stateRow j.r j.h x w i).age.on < j.s.U-1 := by
  have ready (k : ℕ) (on : around i m k) (w : Time) (h : w ∈ Set.Icc a b) :=
    (old w h).before z (on.weaken (Nat.le_succ _)) (before _ h)
  have all := strip_expand_boundOn (cap:=j.s.U-1) f z warm old
    (fun k l w h => ⟨ready k l w h,(ready k l w h).le⟩) clean bt cost
  exact fun w d => ⟨(all w d).1,((all w d).2 i ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩).1⟩

end Stage

end
end Gacs.Paper.Frontier
