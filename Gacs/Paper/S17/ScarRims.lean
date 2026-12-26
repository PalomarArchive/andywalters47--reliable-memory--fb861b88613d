module

public import Gacs.Paper.S17.ScarNarrow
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

/-! §17.2(3). Choose a genuine Δ-or-2Δ window without assuming which addresses will be lost. -/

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

/-- Every pitch outside the proposed incident window remains
accessible, even when the window is clipped at a true end. -/
def contained (e : j.RecoveryWindow) (r : Rims j.s) :=
   ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → e.shielded k

/-- The event of actual damage to some service pitch supplies an
ordered interval of at most 21 consecutive possible bad addresses. -/
theorem scar_interval (active : ∃ k < j.s.Q, e.scar k) :
    ∃ l r : ℕ, l < r ∧ r ≤ j.s.Q ∧ r ≤ l+delta ∧
      ∀ k < j.s.Q, e.scar k → l ≤ k ∧ k < r := by
  let v := (Finset.range j.s.Q).filter e.scar
  obtain ⟨y,inside₀,g⟩ := active
  have yes : v.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside₀,g⟩⟩
  let l := v.min' yes
  let r := v.max' yes
  have ls := (Finset.mem_filter.mp (v.min'_mem yes)).2
  obtain ⟨lt,rs⟩ := Finset.mem_filter.mp (v.max'_mem yes)
  exact ⟨l,r+1,Nat.lt_succ_of_le (Finset.min'_le _ _ (v.max'_mem yes)),Finset.mem_range.mp lt,
    e.scar_span ls rs,fun _ size h =>
      let mem := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr size,h⟩
      ⟨Finset.min'_le _ _ mem,Nat.lt_succ_of_le (Finset.le_max' _ _ mem)⟩⟩

/-- At most one side is close enough to lose its whole end.
Include 22 pitches there to leave the next shoulder a genuine
21-pitch thaw strip. The retained opposite end remains a wing. -/
theorem select_rims (size : 100000000000 ≤ j.s.Q)
    (active : ∃ k < j.s.Q, e.scar k) :
    ∃ r : Rims j.s, e.contained r := by
  obtain ⟨l,r,lr,rq,small,sub⟩ := scar_interval active
  let start := if l ≤ delta then 0 else min l (j.s.Q-(delta+1))
  let stop := if j.s.Q ≤ r+delta then j.s.Q else max r (delta+1)
  have bound : start ≤ l ∧ r ≤ stop ∧ stop ≤ j.s.Q ∧ stop-start ≤ 2*delta ∧
      (0 < start → stop < j.s.Q → stop-start ≤ delta) := by
    unfold start stop
    unfold delta at *
    split_ifs <;> omega
  refine ⟨⟨start,stop,by omega,bound.2.2.1,bound.2.2.2.1,bound.2.2.2.2⟩,?_⟩
  intro k g out
  change k < start ∨ stop ≤ k at out
  refine ⟨g,fun h => by have := sub k g h; omega,?_⟩
  by_cases inner : Stage.inside j.s k delta
  · exact Or.inr inner
  left
  have c : center j.s = (j.s.Q:ℤ)/2 := by unfold center; omega
  have u : start ≤ j.s.Q-(delta+1) ∧ delta+1 ≤ stop := by
    unfold start stop
    unfold delta
    split_ifs <;> omega
  unfold Stage.inside delta at inner
  unfold delta at u
  refine ⟨g,?_,?_⟩
  · intro near n nk h
    have := sub n (by omega) h
    omega
  intro near n nq kn h
  have := sub n nq h
  omega
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
