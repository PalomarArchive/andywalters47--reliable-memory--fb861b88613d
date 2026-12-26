module

public import Gacs.Paper.S17.FinalPitch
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

/-! §17.2. Separate a site facing the disputed seam from ordinary measured shoulder sites. -/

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

/-- At any actual service read yielding a height minimum,
the forward side supplies both a positive height difference
and the remaining mark or the genuine strict discrepancy. -/
theorem fore_ready (r : Bool) (le : n < 20)
    (late : a+2772*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    let z := signal j x k r n t
    Matched z.center.toCell (z.side r).toCell r ∧
    0 < jump z.center.raise z.center.toCell (z.side r).toCell ∧
    (1 < jump z.center.raise z.center.toCell (z.side r).toCell ∨ agreesAt z.center (z.side r)) := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  dsimp only
  rw [(q.marked_at r le.le late stop).2]
  cases n with
  | zero =>
    rw [(q.tip r h).2]
    have jump := q.inclined h r
    exact ⟨(q.face r h).2.1,lt_of_lt_of_le (by decide : (0:ℤ)<3) jump,
      Or.inl (lt_of_lt_of_le (by decide : (1:ℤ)<3) jump)⟩
  | succ n =>
    rw [q.forward_pitch r (by omega : n ≤ 41) h]
    obtain ⟨_,above⟩ := ready
    have higher : up j x k a r t (n+1) < up j x k a r t n := by simpa using above
    refine ⟨?_,sub_pos.mpr higher,Or.inr ?_⟩
    · have pair := Seventeen.reversed (q.paired_back r (by omega : n ≤ 42) h)
      rw [Bool.not_not,(q.rear r (by omega : n ≤ 42) h).2] at pair
      rw [(q.fore r (by omega : n ≤ 42) h).2]
      exact pair
    rw [(q.fore r (by omega : n ≤ 42) h).2]
    have marked := q.marked_at r (by omega : n ≤ 20) late stop
    refine ⟨?_,marked.2.trans (q.marked_at r le.le late stop).2.symm⟩
    change ((signal j x k r n t).center.frozen.val) ≠ 0
    have p := marked.1
    unfold points at p
    split at p <;> omega
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
