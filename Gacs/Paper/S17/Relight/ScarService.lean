module

public import Gacs.Paper.S17.RivalService
public import Gacs.Paper.S17.Relight.ScarBids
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

/-! §17.2. Split only genuine unsettled late incidents by actual physical failure. A terminal history with an empty aperture needs no interior or rear test. -/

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



variable {r : Rims j.s} {u : Time}

/-- An old member still exists inside the opening at the start of the crossings. -/
def incumbent (e : j.RecoveryWindow) (r : Rims j.s) (u : Time) :=
  ∃ n, r.L ≤ n ∧ n < r.R ∧
    member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u)

/-- A contrary stale wish can only be charged on a turn with a
pre-existing member, and on a band containing the precise cutoff.
The two exceptional loss cases are the only ones involving death. -/
inductive Interruption (e : j.RecoveryWindow) (r : Rims j.s) (v a b u : Time) : Prop
  | exterior (loss : ¬e.noThird r v a b (j.warmEnd u r))
  | seam (failure : ¬j.seams e.y u r)
  | death (old : e.incumbent r u)
      (loss : ¬j.noInterruption e.y (purged j.A u) (j.warmEnd u r) r)
  | rear (old : e.incumbent r u) (failure : ¬j.backingAt e.y (purged j.A u) r)
  | bid (old : e.incumbent r u)
      (stale : Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r))
      (blocked : ¬e.issuing r u)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Service on a late opening follows without a full-strip
eligibility or request test. All residual cases are actual events
or failures of the stated physical observations. -/
theorem serviced_or_interrupted (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Rising r v b) :
    e.lit v ∨ e.Interruption r v a b (v+45490*j.s.high) := by
  let u := v+45490*j.s.high
  by_cases edge : e.noThird r v a b (j.warmEnd u r)
  · by_cases meet : j.seams e.y u r
    · by_cases old : e.incumbent r u
      · by_cases alive : j.noInterruption e.y (purged j.A u) (j.warmEnd u r) r
        · by_cases rear : j.backingAt e.y (purged j.A u) r
          · by_cases bids : e.issuing r u
            · exact .inl (q.served f init big shape ⟨edge,alive,bids,rear,meet⟩)
            have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
            have h : r.R < j.s.Q := by have := shape.R;omega
            obtain ⟨short,last⟩ := q.middle_dates l h
            have seen := q.held_by_edge f shape short last edge
            exact .inr (.bid old (Classical.byContradiction fun no =>
              bids (q.bids_no_loss f (le_trans (by decide) shape.L) (by have := shape.R;omega) shape.cover le_rfl last seen no)) bids)
          exact .inr (.rear old rear)
        exact .inr (.death old alive)
      exact .inl (q.empty_lit f init big shape edge
        (fun n lo hi seen => old ⟨n,lo,hi,seen⟩) meet)
    exact .inr (.seam meet)
  exact .inr (.exterior edge)
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
