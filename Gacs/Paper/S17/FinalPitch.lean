module

public import Gacs.Paper.S17.FinalWatch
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

/-! §17.2. Read controller height differences exactly, including at the colony center. -/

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


namespace Duel
variable (q : Duel j x k a b)
include q

/-- Every measured pair has a true signed height step.
The result concerns ordinary ages, so there is no hidden wrap. -/
theorem pitch (r : Bool) (le : n ≤ 41) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r n t
    let v := up j x k a r t
    (v (n+1) = v n + 1 ∨ v n = v (n+1)+1) ∧
    ∀ d, jump d z.center.toCell (z.side (!r)).toCell =
      signed d (axis (plate j x t (tooth k r (n+1)))) -
      signed d (axis (plate j x t (tooth k r n))) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2
  have paired := (q.arm r (by omega : n < 44) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have m : Matched (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) :=
    j.open_match ((q.life _ left).live t h) ((q.life _ right).live t h) paired
  have range := q.range
  constructor
  · have dist := joined_heightOn (s:=j.s) m (represents_self _) (represents_self _)
      (by omega) (by omega) paired
    simp only [up,signed,axis]
    split <;> omega
  intro d
  rw [(q.rear r (by omega : n ≤ 42) h).2]
  change jump d (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)

/-- Both physical arms have the unit slopes of the §17.2
local correction argument. -/
theorem incline (r : Bool) (h : t ∈ Set.Icc a b) :
    slope (up j x k a r t) 20 :=
  fun _ le => (q.pitch r (by omega) h).1

/-- A predecessor inside the shoulder has the reverse height difference. -/
theorem forward_pitch (r : Bool) (le : n ≤ 41) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r (n+1) t
    let v := up j x k a r t
    jump (resolve j x k a r) z.center.toCell (z.side r).toCell = v n - v (n+1) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2
  have paired := (q.arm r (by omega : n < 44) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have range := q.range
  dsimp only
  rw [(q.fore r (by omega : n ≤ 42) h).2]
  change jump _ (plate j x t (tooth k r (n+1))) (plate j x t (tooth k r n)) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
