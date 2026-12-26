module

public import Gacs.Paper.S17.RidgeAt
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

/-! §17.2. Place the same recovery window at the last unstruck face before a contested installation. -/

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

/-- Shift a face one tested pitch toward the damage. The trimmed
interval still contains every untested pitch. -/
theorem advance_rim (cover : e.contained r) (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (gap : r.L < r.R) (g : e.shielded m) (edge : mouth (j:=j) r k dir)
    (side : if dir then m=k+1 else k=m+1) :
    ∃ s : Rims j.s, 46 ≤ s.L ∧ s.R + 46 ≤ j.s.Q ∧ e.contained s ∧
      mouth (j:=j) s m dir ∧ ∀ n, flank (j:=j) s n → n=m ∨ flank (j:=j) r n := by
  have small := r.middle (by omega) (by omega)
  have ends := r.ends
  have rel := edge.2.2
  cases dir
  · change k=m+1 at side
    change k=r.R at rel
    let s : Rims j.s := ⟨r.L,r.R-1,by omega,by omega,by omega,by intros;omega⟩
    refine ⟨s,L,by dsimp [s];omega,?_,?_,?_⟩
    · intro n h out
      by_cases eq : n=m
      · rwa [eq]
      apply cover _ h
      dsimp [s] at out
      omega
    · simp only [mouth,s,Bool.false_eq_true,ite_false]
      omega
    intro n h
    simp only [flank,s] at h ⊢
    omega
  change m=k+1 at side
  change k+1=r.L at rel
  let s : Rims j.s := ⟨r.L+1,r.R,by omega,by omega,by omega,by intros;omega⟩
  refine ⟨s,by dsimp [s];omega,R,?_,?_,?_⟩
  · intro n h out
    by_cases eq : n=m
    · rwa [eq]
    apply cover _ h
    dsimp [s] at out
    omega
  · simp only [mouth,s,ite_true]
    omega
  intro n h
  simp only [flank,s] at h ⊢
  omega

/-- The terminal observation of a lost original member at an actual
exterior face. The entire rear still stands at this observation. -/
def collapse (e : j.RecoveryWindow) (r : Rims j.s) (m : ℕ) (a b t : Time) :=
  let x := Nineteen.place j.s e.y m
  ∃ s ∈ Set.Ioc b t, ∃ u ∈ Set.Ioo b s, PhysicalRead j.A x u s ∧
    ¬member j.A x s ∧ e.planted r a u ∧ j.flagged x u = true ∧ j.dieLeft x u = 1

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
