module

public import Door22.Pin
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

/-- A real extreme struck pitch supplies the inner boundary of an
unseparated opening. If both sides are separated take 21 pitches. -/
theorem choose_end (init : j.startBirth) (q : e.Urgent i v a b) (tip : nearTipL e)
    (edge : brink e) : ∃ r : Rims j.s, ChosenEnd e r := by
  have size := q.core.size
  by_cases away : e.Apart true ∧ e.Apart false
  · obtain ⟨r,border,shape,_⟩ := brink_exterior init q edge
    exact ⟨r,shape,by omega,fun _ => by unfold Rims.length;omega,fun no => (no away).elim⟩
  let X := (Finset.range j.s.Q).filter e.scar
  obtain ⟨k,on,hit,_⟩ := tip
  have used : X.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,hit⟩⟩
  rcases small_end hit_twelve away with left|right
  · let h := X.max' used
    have atMax : h ∈ X := Finset.max'_mem X used
    have ⟨room,strike⟩ := Finset.mem_filter.mp atMax
    have bound : h < 18 := left h (Finset.mem_range.mp room) strike
    let r : Rims j.s := ⟨0,h+1,by omega,by omega,by unfold delta;omega,fun _ _ => by unfold delta;omega⟩
    have l : r.L = 0 := rfl
    have u : r.R = h+1 := rfl
    have short : r.length ≤ 18 := by unfold Rims.length; omega
    have clear : e.nearClear r := by
      intro i on outside bad
      have max : i ≤ h := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,bad⟩ : i ∈ X)
      omega
    exact ⟨r,⟨by omega,by omega,clear⟩,.inl l,fun both => (away both).elim,fun _ =>
      ⟨short,.inl ⟨l,by rw [u];exact strike⟩⟩⟩
  let h := X.min' used
  have atMin : h ∈ X := Finset.min'_mem X used
  have ⟨room,strike⟩ := Finset.mem_filter.mp atMin
  have on : h < j.s.Q := Finset.mem_range.mp room
  have bound := right h on strike
  let r : Rims j.s := ⟨h,j.s.Q,by omega,le_rfl,by unfold delta;omega,fun _ _ => by unfold delta;omega⟩
  have l : r.L = h := rfl
  have u : r.R = j.s.Q := rfl
  have short : r.length ≤ 18 := by unfold Rims.length; omega
  have clear : e.nearClear r := by
    intro i inside outside bad
    have min : h ≤ i := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside,bad⟩ : i ∈ X)
    omega
  exact ⟨r,⟨by omega,by omega,clear⟩,.inr u,fun both => (away both).elim,fun _ =>
    ⟨short,.inr ⟨u,strike⟩⟩⟩

end
end Gacs.Paper.Frontier.GTargets
