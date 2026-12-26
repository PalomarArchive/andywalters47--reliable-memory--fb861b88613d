module

public import Gacs.Paper.S17.AperturePath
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

/-! §17.2. A grant chain fixes the observed pair, in either direction. -/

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

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi


/-- The real adjacent positions behind a new occupant stay inside
the colony even at the full depth of the rear test. -/
theorem StripOn.port (count : n ≤ delta) :
    RecoveryWindow.behind k dir n < j.s.Q ∧ ((RecoveryWindow.behind k dir n:ℕ):ℤ) ≠ endAddr j.s (!dir) ∧
    near j.A (Nineteen.place j.s x (RecoveryWindow.behind k dir n)) (!dir) =
      Nineteen.place j.s x (RecoveryWindow.behind k dir (n+1)) := by
  have L := g.L
  have R := g.R
  change n ≤ 21 at count
  cases dir
  · simp [RecoveryWindow.behind,endAddr]
    exact ⟨by omega,by omega,(j.pitch_next _ _).1⟩
  simp [RecoveryWindow.behind,endAddr]
  have eq : k-n = k-(n+1)+1 := by omega
  refine ⟨by omega,by omega,?_⟩
  rw [eq]
  exact (j.pitch_next _ _).2

/-- After the original grant each backward shift sees two
members with actual sibling fields, even in the presence of
previously sampled commands. -/
theorem StripOn.link (f : funded j.s) (chain : j.chainAt x r a u k dir)
    (au : a ≤ u) (now : u ≤ t) (stop : t ≤ b) (count : n ≤ delta) :
    let y := Nineteen.place j.s x (RecoveryWindow.behind k dir n)
    let z := Nineteen.place j.s x (RecoveryWindow.behind k dir (n+1))
    member j.A y t ∧ member j.A z t ∧
    siblings (atCell j.A ⟨y,t⟩) (atCell j.A ⟨z,t⟩) (!dir) := by
  have paid := g.pair lo hi f chain au now stop count
  cases dir
  · simp only [ix,RecoveryWindow.behind,Bool.false_eq_true,ite_false,Bool.not_false] at paid ⊢
    rw [←Nat.add_assoc]
    exact paid
  have L := g.L
  change n ≤ 21 at count
  have step : k-n = k-(n+1)+1 := by omega
  simp only [ix,RecoveryWindow.behind,ite_true,Bool.not_true] at paid ⊢
  rw [step]
  exact ⟨paid.2.1,paid.1,Thirteen.swap _ _ _ paid.2.2⟩
end Chain
end Stage

end
end Gacs.Paper.Frontier
