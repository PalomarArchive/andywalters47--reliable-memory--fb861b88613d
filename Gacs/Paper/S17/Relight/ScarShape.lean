module

public import Gacs.Paper.S17.Relight.ScarLate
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

/-! §17.2. Separate late interior hits from the three geometric or temporal exceptions. A width exception comes with a pair of actual damaged tests, not just a loose box chosen for the proof. -/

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



/-- Reaching the main post-Purge calculation can only fail here
because (i) 20 or 21 pitches are required, (ii) the clock wave
has not been paid for yet, or (iii) the scar meets an end band. -/
inductive Marginal (e : j.RecoveryWindow) (v : Time) : Prop
  | wide (k l : ℕ) (lq : l < j.s.Q) (left : e.scar k) (right : e.scar l)
      (separation : k+19 ≤ l)
  | early (young : v < e.u+(66*j.s.Q+66:Time)*j.s.high)
  | outer (k : ℕ) (on : k < j.s.Q) (hit : e.scar k)
      (nearEnd : k < 150090 ∨ j.s.Q ≤ k+150090)
  | low (turned : Shift.back ≠ 0) (t : Time) (before : t ≤ v) (near : v ≤ t+20*j.s.high) (k : ℕ)
      (inner : recessed j.s (150024+64) k) (small : (stateRow j.r j.h e.y t k).age.on < 150024)

/-- The actual first and last struck tests leave room for exactly
one spare pitch on each side if the scar spans at most 19. -/
theorem fitRims (v : Time) (active : ∃ k < j.s.Q, e.scar k)
    (regular : ¬e.Marginal v) : ∃ r, e.Padded r v := by
  let sites := (Finset.range j.s.Q).filter e.scar
  obtain ⟨k,on,z⟩ := active
  have someSite : sites.Nonempty :=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,z⟩⟩
  let l := sites.min' someSite
  let h := sites.max' someSite
  have wl : l ∈ sites := sites.min'_mem someSite
  have wh : h ∈ sites := sites.max'_mem someSite
  have lq := Finset.mem_range.mp (Finset.mem_filter.mp wl).1
  have hq := Finset.mem_range.mp (Finset.mem_filter.mp wh).1
  have L := (Finset.mem_filter.mp wl).2
  have H := (Finset.mem_filter.mp wh).2
  have lh : l ≤ h := Finset.min'_le _ _ wh
  have lo : 150090 ≤ l := le_of_not_gt fun e => regular (.outer l lq L (.inl e))
  have hi : h+150090 < j.s.Q := lt_of_not_ge fun e => regular (.outer h hq H (.inr e))
  have short : h < l+19 := lt_of_not_ge fun e => regular (.wide l h hq L H e)
  let r : Rims j.s := ⟨l-1,h+2,by omega,by omega,by unfold delta;omega,
    fun _ _ => by unfold delta;omega⟩
  refine ⟨r,by dsimp [r];omega,by dsimp [r];omega,by dsimp [r];omega,?_,
    le_of_not_gt fun w => regular (.early w),
    or_iff_not_imp_left.mpr fun turned t before near k inner =>
      le_of_not_gt fun small => regular (.low turned t before near k inner small)⟩
  intro m good hit
  have site : m ∈ sites := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr good,hit⟩
  have a : l ≤ m := Finset.min'_le _ _ site
  have c : m ≤ h := Finset.le_max' _ _ site
  dsimp [r]
  omega
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
