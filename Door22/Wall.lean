module

public import Door22.Return
public import Door22.Sides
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

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time}
  {i k g n m : ℕ} {x y z O : ℤ} {c : Bool} {r : Rims j.s}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The cut covers every overlapping colony. It uses none of the four
geometric exclusions in EndPulse, and retains the full age reserve. -/
theorem door_wall (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (tight : GTargets.TightEnd e r) (nonempty : 0 < r.length)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (side : (O < e.y ∧ e.y < O+(j.s.Q:ℤ)*j.s.B ∧ r.L ≤ 2 ∧
        e.y-22*(j.s.B:ℤ) ≤ x ∧ x ≤ e.y+((r.R:ℤ)-22)*j.s.B) ∨
      (e.y < O ∧ O < e.y+(j.s.Q:ℤ)*j.s.B ∧ j.s.Q ≤ r.R+2 ∧
        e.y+((r.L:ℤ)+21)*j.s.B ≤ x ∧ x ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B))
    (day : t ∈ Set.Icc (v+22*j.s.high) T) (occ : hosted j.A O x t) :
    ¬Seventeen.durable (atCell j.A ⟨x,t⟩) (15000000*j.s.Q) := by
  have size := q.core.size
  have source : ∃ c, DoorSite e r O x c := by
    obtain ⟨small,ends⟩ := tight
    unfold Rims.length at nonempty small
    rcases side with ⟨lt,over,left,low,high⟩|⟨lt,over,right,low,high⟩
    · obtain ⟨zero,strike⟩ := ends.resolve_right (fun h => by have := h.1; omega)
      exact ⟨true,site_left (by omega) (by omega) (by omega) strike lt over low high occ⟩
    obtain ⟨top,strike⟩ := ends.resolve_left (fun h => by have := h.1; omega)
    exact ⟨false,site_right (by omega) (by omega) (by omega) strike lt over low high occ⟩
  obtain ⟨c,n,g,m,k,lo,hi,bank,first,stop,rfl⟩ := source
  exact bank.no_foreign q f init big cover last seen first stop day occ

theorem outer_tight (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (tight : GTargets.TightEnd e r) (nonempty : 0 < r.length)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) : e.OuterGate r v T := by
  intro O z zone side t day host old
  refine q.door_wall f init big cover tight nonempty last seen ?_ day host ?_
  · rcases side with ⟨lt,over,left,_,_,_,_,low⟩|⟨lt,over,right,_,_,_,_,high⟩
    · exact .inl ⟨lt,over,left,zone.1,low⟩
    exact .inr ⟨lt,over,right,high,zone.2⟩
  have size := q.core.size
  exact old.imp_right (fun h => by omega)

theorem pulse_at_end (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (chosen : GTargets.ChosenEnd e r) (first : v+35632*j.s.high ≤ s)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) : e.EndPulse r s T := by
  by_cases sides : e.Apart true ∧ e.Apart false
  · exact q.pulse_of_apart f init big sides.1 sides.2 chosen.shape.short chosen.shape.clear first last seen
      (q.center_past f big Contested.clip_clear)
  by_cases pos : 0 < r.length
  swap
  · intro _ _ _ l h
    unfold Rims.length at pos
    omega
  apply q.pulse_of_gate f chosen.shape.short chosen.shape.clear _ last seen
    (q.outer_tight f init big chosen.shape.clear (chosen.tight sides) pos last seen)
  rw [add_assoc,← add_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

