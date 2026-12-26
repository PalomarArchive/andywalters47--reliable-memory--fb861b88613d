module

public import Gacs.Paper.S17.FinalView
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

/-! §17.2. Read the unique source of a new pulse directly from the two arms. -/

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

/-- The opposite endpoint, at a true exposed interface, is
still visible to the local clock. -/
theorem tip (r : Bool) (h : t ∈ Set.Icc a b) :
    (signal j x k r 0 t).adjacent r ∧
    (signal j x k r 0 t).side r = j.markAt (pointAt j x k (!r) 0) t := by
  have peer := q.life _ (Nat.lt_of_succ_lt (q.inside (!r) (n:=0) (by decide)).2)
  exact q.observe r (by decide) h (q.face r h).1 (peer.live t h) (q.face r h).2.1.fit

/-- A discrepancy is a physical source with the proved
constant sign. The opposite rear face remains joined. -/
theorem seed (r : Bool) (h : t ∈ Set.Icc a b) :
    source (signal j x k r 0 t) r (resolve j x k a r) ∧
    discrepancy (rows (signal j x k r 0 t)) r := by
  apply wants _ _ _ _ (q.rear r (by decide) h).1
  · rw [(q.tip r h).2]; exact (q.face r h).2.1
  · rw [(q.tip r h).2]; exact (q.face r h).2.2
  · rw [(q.tip r h).2]; exact lt_of_lt_of_le (by decide : (1:ℤ)<3) (q.inclined h r)

/-- A measurement always has a visible side, including right at
the join. No other site can invent a new discrepancy. -/
theorem view_sides (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) (side : Bool) :
    (signal j x k r n t).adjacent side ∧
      (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) := by
  have both (p : Thirteen.paired (rows (signal j x k r n t)) side) :
      (signal j x k r n t).adjacent side ∧
        (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) :=
    ⟨p.1,fun _ y => y.2 (link_facts _ _ _ p.2).1⟩
  rcases show side = (!r) ∨ side = r by cases side <;> cases r <;> decide with e|e
  · rw [e] at both ⊢
    exact both (q.rear r le h).1
  rw [e] at both ⊢
  cases n
  · exact ⟨(q.tip r h).1,fun p => False.elim (p rfl)⟩
  · exact both (q.fore r (by omega) h).1
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
