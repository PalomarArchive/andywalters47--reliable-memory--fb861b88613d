module

public import Gacs.Paper.S17.Relight.SlowStrip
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

/-! §17.2. One ordinary pitch advances in at most one exposure interval. -/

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



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}


variable (h : StripOn j x r a b)
include h

theorem StripOn.facing (on : k < j.s.Q)
    (inside : if dir then k+1 < j.s.Q else 0 < k)
    (when₀ : t ∈ Set.Icc a b)
    (alive : member j.A (Seventeen.baseAt j.A x k) t) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).toHead := by
  have idx := h.stay.aligned k on t when₀.1 when₀.2 alive
  unfold endCell Twelve.index
  change (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).addr.val % (j.s.Q:ℤ) ≠ _
  rw [idx,Int.emod_eq_of_lt (by omega) (by omega)]
  change (k:ℤ) ≠ endAddr j.s dir
  cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] at inside ⊢ <;> omega

/-- When a retained member has to see a sibling on its ordinary
side, that sibling is an actual member at the next pitch. It can
arrive during this interval and need not be born by this donor. -/
theorem StripOn.advance (f : funded j.s) (on : k < j.s.Q)
    (inside : if dir then k+1 < j.s.Q else 0 < k)
    (l : r.L ≤ m) (h₁ : m < r.R)
    (next : near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x m)
    (early : a ≤ u) (room : u+3200300*j.s.high ≤ b)
    (alive : member j.A (Seventeen.baseAt j.A x k) u) :
    member j.A (Seventeen.baseAt j.A x m) (u+3200300*j.s.high) := by
  have safe := h.safe k on
  have source := retained_run h.stay h.safe.checks on early (le_self_add.trans room) le_rfl alive
  obtain ⟨z,date,meet⟩ := contact_in (dir:=dir) (safe.narrow early le_rfl)
    source le_rfl room (fun t d => h.facing (dir:=dir) on inside
      ⟨early.trans d.1,d.2.trans room⟩ (source.live _ ⟨d.1,d.2.trans room⟩))
  have time : z ∈ Set.Icc a b := ⟨early.trans date.1,date.2.trans room⟩
  have prev := source.live z ⟨date.1,time.2⟩
  have side := h.facing (dir:=dir) on inside time prev
  have back : near j.A (Seventeen.baseAt j.A x m) (!dir) =
      Seventeen.baseAt j.A x k := by rw [←next,opposite_pitch]
  have grid := h₁.trans_le r.inside
  have claim := actual_peer (j:= !dir) (h.safe m grid) j.ground (j.protocol f).table
    time.1 time.2 (h.age m l h₁)
  rw [back,Bool.not_not] at claim
  unfold contact at meet
  rw [next] at meet
  exact h.stay.stays m grid z time.1 time.2 (claim prev side meet) _ date.2 room

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
