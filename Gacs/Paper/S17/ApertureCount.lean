module

public import Gacs.Paper.S17.ApertureLock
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

/-! §17.2. Price the load of each grant against a new member, so it cannot exhaust Healing. -/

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

/-- Occupied interior seats count once, even with many updates.
The counter only counts genuine members in the original aperture. -/
def stock (j : Stage p d) (x : ℤ) (r : Rims j.s) (t : Time) : Finset ℕ :=
  (Finset.Ico r.L r.R).filter (fun n => member j.A (Seventeen.baseAt j.A x n) t)

/-- Each surviving recipient that was absent at a read strictly
increases the count from that read to the end of the prefix. -/
theorem StripOn.step_count (start : a ≤ u) (order : u ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t)
    (off : ¬member j.A (Seventeen.baseAt j.A x k) u) :
    (stock j x r u).card < (stock j x r t).card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro m h
    obtain ⟨on,live⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨on,g.current.stays _
      ((Finset.mem_Ico.mp on).2.trans_le r.inside) _ start (order.trans stop) live _ order stop⟩
  intro incl
  have mem : k ∈ stock j x r t := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,live⟩
  exact off (Finset.mem_filter.mp (incl mem)).2

/-- The parent is the physical neighbor either inside the strip
or at an old lip. Both directions use real pitches. -/
theorem StripOn.next (dir : Bool) : ∃ n,
    near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x n ∧
    (r.L ≤ n ∧ n < r.R ∨ lip (j:=j) r n) := by
  have L := g.L
  have R := g.R
  have eq := (g.port (dir:=!dir) (n:=0) lo hi (by decide)).2.2
  simp only [Bool.not_not] at eq
  refine ⟨RecoveryWindow.behind k (!dir) 1,?_,?_⟩
  · simp only [RecoveryWindow.behind,Nat.sub_zero,Nat.add_zero,ite_self] at eq ⊢
    exact eq
  cases dir <;> simp [RecoveryWindow.behind,lip,flank] <;> omega

/-- Old lips must carry zero at the read of the first grant,
which can precede the aperture's initial date by one high dwell. -/
def zeros (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) :=
  ∀ l, lip (j:=j) r l → ∀ t, a < t+j.s.high → t ≤ b →
    loadAt j.fields ⟨Seventeen.baseAt j.A x l,t⟩ = 0
end Chain
end Stage

end
end Gacs.Paper.Frontier
