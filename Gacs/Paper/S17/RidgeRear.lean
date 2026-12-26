module

public import Gacs.Paper.S17.RidgeFront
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

/-! §17.2. The protected rear of either physical boundary. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- Direction points toward the disputed interval.
The two boundary cases can be used independently. -/
def mouth (r : Rims j.s) (k : ℕ) (dir : Bool) :=
  45 ≤ r.L ∧ r.R+45 ≤ j.s.Q ∧ (if dir then k+1=r.L else k=r.R)

def behind (k : ℕ) (dir : Bool) (n : ℕ) := if dir then k-n else k+n

/-- Every rear address used by the actual depth check
lies inside the undisturbed piece. -/
theorem mouth.ext (edge : mouth (j:=j) r k dir) (short : m ≤ delta) :
    flank (j:=j) r (behind k dir m) := by
  have cut := r.le
  change m ≤ 21 at short
  cases dir <;> simp [mouth,flank,behind] at edge ⊢ <;> omega

/-- Each port checked from that address faces the next
protected site, without crossing an end. -/
theorem mouth.port (edge : mouth (j:=j) r k dir) (short : m < delta) :
    ((behind k dir m:ℕ):ℤ) ≠ endAddr j.s (!dir) ∧
    near j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir) =
      Nineteen.place j.s e.y (behind k dir (m+1)) := by
  have cut := r.le
  change m < 21 at short
  cases dir
  · simp [mouth,behind,endAddr] at edge ⊢
    exact ⟨by omega,(j.pitch_next _ _).1⟩
  simp [mouth,behind,endAddr] at edge ⊢
  have eq : k-m = k-(m+1)+1 := by omega
  refine ⟨by omega,?_⟩
  rw [eq]
  exact (j.pitch_next _ _).2
/-- The undisturbed piece reaches one address beyond the depth check. -/
theorem mouth.ext_far (edge : mouth (j:=j) r k dir) (short : m ≤ delta+1) :
    flank (j:=j) r (behind k dir m) := by
  have cut := r.le
  change m ≤ 22 at short
  cases dir <;> simp [mouth,flank,behind] at edge ⊢ <;> omega

/-- The last address of the depth check also faces a protected site. -/
theorem mouth.port_far (edge : mouth (j:=j) r k dir) (short : m ≤ delta) :
    ((behind k dir m:ℕ):ℤ) ≠ endAddr j.s (!dir) ∧
    near j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir) =
      Nineteen.place j.s e.y (behind k dir (m+1)) := by
  have cut := r.le
  change m ≤ 21 at short
  cases dir
  · simp [mouth,behind,endAddr] at edge ⊢
    exact ⟨by omega,(j.pitch_next _ _).1⟩
  simp [mouth,behind,endAddr] at edge ⊢
  have eq : k-m = k-(m+1)+1 := by omega
  refine ⟨by omega,?_⟩
  rw [eq]
  exact (j.pitch_next _ _).2
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
