module

public import Gacs.Paper.S17.Relight.ScarRoute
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

/-! §17.2. Select the smallest damaged interval for all widths,
including 20 and 21. No age maturity or spare interior donors.
Only a true end hit in the 45-pitch margin is exceptional. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



def nearEdge (e : j.RecoveryWindow) :=
  ∃ k < j.s.Q, e.scar k ∧ (k < 45 ∨ j.s.Q ≤ k+45)

/-- Minimal enclosing interval. The two extremal tests are actual
hits, including when a scar is disconnected. -/
structure Band (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  l : 45 ≤ r.L
  h : r.R+45 ≤ j.s.Q
  gap : r.L < r.R
  first : e.scar r.L
  last : e.scar (r.R-1)
  cover : e.contained r

theorem locate_band
    (active : ∃ k < j.s.Q, e.scar k) (far : ¬e.nearEdge) :
    ∃ r, e.Band r := by
  let hits := (Finset.range j.s.Q).filter e.scar
  obtain ⟨n,on,hit⟩ := active
  have ne : hits.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,hit⟩⟩
  let l := hits.min' ne
  let h := hits.max' ne
  have low : l ∈ hits := hits.min'_mem ne
  have high : h ∈ hits := hits.max'_mem ne
  obtain ⟨onL,start⟩ := Finset.mem_filter.mp low
  obtain ⟨onH,last⟩ := Finset.mem_filter.mp high
  have lq := Finset.mem_range.mp onL
  have hq := Finset.mem_range.mp onH
  have left : 45 ≤ l := le_of_not_gt fun z => far ⟨_,lq,start,.inl z⟩
  have right : h+45 < j.s.Q := lt_of_not_ge fun z => far ⟨_,hq,last,.inr z⟩
  have gap : l ≤ h := Finset.min'_le _ _ high
  have limit : h < l+delta := e.scar_span start last
  let r : Rims j.s := ⟨l,h+1,by omega,by omega,by omega,fun _ _ => by omega⟩
  refine ⟨r,left,by dsimp [r];omega,Nat.lt_succ_of_le gap, start, last,?_⟩
  have band (z : ℕ) (ok : z < j.s.Q) (p : e.scar z) : l ≤ z ∧ z ≤ h := by
    have w : z ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ok,p⟩
    exact ⟨Finset.min'_le _ _ w,Finset.le_max' _ _ w⟩
  intro k valid out
  change k < l ∨ h+1 ≤ k at out
  refine ⟨valid,fun z => by have := band k valid z;omega,?_⟩
  by_cases mid : Stage.inside j.s k delta
  · exact .inr mid
  left
  unfold Stage.inside delta at mid
  refine ⟨valid,?_,?_⟩
  · intro z m sm h₀
    have := band m (by omega) h₀
    unfold center at z
    omega
  intro z m mq km h₀
  have := band m mq h₀
  unfold center at z
  omega
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
