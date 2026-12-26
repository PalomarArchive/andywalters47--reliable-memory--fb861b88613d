module

public import Gacs.Paper.S17.PatchExtend
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §16.4. Explicit finite speed through a removed island. -/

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

/-- A finite cone of clean calls protects an entire column through its
first late reading. Shrink the old strip by one site per quarter-dwell.
The initial two dwells provide the measured read history at the base. -/
theorem strip_cone (f : funded j.s) {n : ℕ} (z : inside j.s i (m+n))
    (warm : a+2*j.M.P.upper ≤ b)
    (seed : ∀ w ∈ Set.Icc a b, rowOn j.r j.h x w ∧ j.belowAtOn x i w)
    (before : ∀ w ∈ Set.Ico a t, j.belowAtOn x i w)
    (clean : j.cleanStrip x i (m+n) a t)
    (bt : b ≤ t) (cost : t ≤ b+n*(j.M.P.lower/4)) :
    ∀ w ∈ Set.Icc a t, j.StripOn x i m w ∧
      (stateRow j.r j.h x w i).age.on < j.s.U-1 := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at cost
    have eq := bt.antisymm cost
    subst t
    intro w h
    have row := whole_stripOn z (seed _ h).1
    refine ⟨row,lt_trans (Nat.lt_succ_self _) (row.before z ?_ (seed _ h).2)⟩
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | succ n ih =>
    rw [show m+n.succ=m+1+n by omega] at clean z
    let r := b+n*(j.M.P.lower/4)
    rcases le_or_gt t r with tr|tr
    · have narrow := ih z before clean bt tr
      exact fun w h => ⟨(narrow _ h).1.shrink (Nat.le_succ _),(narrow _ h).2⟩
    have br : b ≤ r := le_self_add
    have cl := clean.sub le_rfl le_rfl tr.le
    have early (w : Time) (h : w ∈ Set.Icc a r) := before w ⟨h.1,h.2.trans_lt tr⟩
    have old := ih z (fun w h => early w ⟨h.1,h.2.le⟩) cl br le_rfl
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
    exact strip_expandOn f (z.smaller (Nat.le_add_right _ _)) (warm.trans br)
      (fun w h => (old w h).1) early (clean.sub (Nat.le_add_right _ _) le_rfl le_rfl) tr cost

end Stage

end
end Gacs.Paper.Frontier
