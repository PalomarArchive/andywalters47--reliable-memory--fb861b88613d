module

public import Finish.Mild
public import Gacs.Paper.S17.ApertureLoad
public import Gacs.Paper.S17.RidgeRenewed
public import Gacs.Paper.S17.RidgeFlag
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

/-! §17.2. Reduce any fresh fatal call to real exposure and Decay at that call. -/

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

/-- The charge at a proposed death read must be on the
front of a real ancestry. Age cannot be wrapping, and by
then every rear Watch-depth has arrived. -/
theorem StripOn.hot (f : funded j.s) (start : a ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (cost : let h := j.readControl (Seventeen.baseAt j.A x k) b
            h.center.2.death.dying = true ∧ h.center.2.death.wait.val = 1 ∧
            (Control.purgeHere h ∨ Control.marksKill h)) :
    Control.marksKill (j.readControl (Seventeen.baseAt j.A x k) b) := by
  let y := Seventeen.baseAt j.A x k
  have tested := g.inspect k (hi.trans_le r.inside)
  obtain ⟨z,w,d,aw,birth⟩ := restoration j.ground (j.protocol f).table tested
    (g.young k lo hi) le_rfl live ⟨a,⟨le_rfl,start⟩,g.empty k lo hi⟩
  have run : MemberRun j.A y w b := ⟨j.ground,birth.ordered,birth.held,fun _ e =>
    tested.check (.inl rfl) (aw.le.trans e.1) e.2⟩
  have m := run.live _ ⟨le_rfl,birth.ordered⟩
  have latent := (birth.born.issued m (j.protocol f).heal).1
  have initial : j.dieLeft y w = 264 :=
    birth_meter (j.physical (atTime j.h z) y _ birth.born.1) latent m
  obtain ⟨die,wait,why⟩ := cost
  have duration := last_margin run initial.ge (final_bill die wait)
  obtain ⟨dir,path⟩ := chain_exists f g.inspect g.current g.young g.empty aw.le birth.ordered m
  have late : w+44*j.s.high ≤ b :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (44:Time) ≤ 260) zero_le) _) duration.le
  have wall := g.depth lo hi f path aw.le late le_rfl
  apply why.resolve_left
  rintro ⟨side,blocked,_,thin|old|⟨mark,final⟩⟩
  · by_cases same : side = dir
    · subst side
      exact wall.2.not_ge thin
    have eq : side = !dir := by revert same;cases side <;>cases dir <;>decide
    subst side
    exact blocked wall.1
  · exact old live
  have young := g.dry lo hi f start le_rfl live mark
  change j.s.U-2*j.s.Q < (stateRow j.r j.h x b k).age.val at final
  omega
end Chain
end Stage

end
end Gacs.Paper.Frontier
