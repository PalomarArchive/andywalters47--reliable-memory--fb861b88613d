module

public import Gacs.Paper.S17.FinalMoves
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

/-! §17.2. Give the exact effect of a marked member write on the integer clock. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- A frozen member, if still present as a member, never finishes, so it
follows exactly the signed correction on the old view. -/
theorem frozen_age {s : Level} {w : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Control.Follows w z) (l : w.center.2.kind = .member) (m : z.kind = .member)
    (held : (Control.cells w).center.frozen.val ≠ 0) :
    z.repair.age = Control.rephase w := by
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨⟨_,_,_,free,_⟩,safe,_⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    rw [age,Control.ageOut,ite_eq_left ⟨l,held⟩]
  exact (safe (.inl (free.resolve_left held).2.1)).elim

/-- Translate the signed offset to the ordinary age difference.
Only the already excluded cut at one of the two ends is needed. -/
theorem age_move {s : Level} {x y : Age s} (large : 2000000 < s.U)
    (low : x.on < s.U-1) (last : y.on < s.U-1) (r : Bool)
    (key : y = adjust x (sign r)) :
    (y.on:ℤ) = x.on + sign r := by
  have cost : offset x y = sign r := by rw [key,adjusted];cases r <;> decide
  have span := age_span (x:=x) (y:=y) (by rw [cost];cases r <;> decide) low last
  rw [←shown_offset,direct_offset _ _ (by change _ < ((y.on:ℤ)-x.on)*2; omega) (by change ((y.on:ℤ)-x.on)*2 ≤ _; omega)] at cost
  change (y.on:ℤ)-x.on = _ at cost
  omega
end Chain
end Stage

end
end Gacs.Paper.Frontier
