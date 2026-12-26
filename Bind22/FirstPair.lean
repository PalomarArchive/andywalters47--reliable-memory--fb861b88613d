module

public import Bind22.NoCrack
public import Gacs.Paper.S17.SourceLife
public import Gacs.Paper.S17.ApertureMirror
public import Gacs.Paper.S17.Recoil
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {u a b r T : Time} {dir : Bool}

theorem first_pair (f : funded j.s) (test : FrontTests j.A x a T)
    (g : Locus.Taken j.A x a T o u b dir)
    (life : MemberRun j.A (near j.A x dir) r u) (old : r+2*j.M.P.upper ≤ b) :
    1 < j.dieLeft (near j.A x dir) b ∧ MemberRun j.A (near j.A x dir) r b ∧
    ∀ w, w ≤ T → b ≤ w → seatedTo j (near j.A x dir) b w → j.contact x dir w := by
  have dt : u < b := (lt_add_of_pos_right u (div_pos j.M.P.pos (by norm_num : (0:Time) < 4))).trans_le g.read
  have inst : Restored j.A x dir u b T :=
    ⟨dt,g.early,g.change,g.grant,g.latest,fun t h => (g.kept t h).2⟩
  have l := g.first.trans dt
  obtain ⟨col,met⟩ := inst.parent j.ground (j.protocol f) test l g.latest
  refine ⟨?_,life.paste col,?_⟩
  · have no := j.no_announcement (x:=near j.A x dir) (a:=u)
      ((g.grant.issued (inst.held b ⟨le_rfl,g.latest⟩) (j.protocol f).heal).2.2.1.2.2.2.2.2.2.1)
    have bill := j.depth_credit col (g.early.trans_le
      (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 42)) _))
    omega
  intro w wT bw stay
  have child : MemberRun j.A x b w := ⟨j.ground,bw,
    fun t h => inst.held t ⟨h.1,h.2.trans wT⟩,
    fun t h => test.check (.inl rfl) (l.le.trans h.1) (h.2.trans wT)⟩
  have donor : MemberRun j.A (near j.A x dir) b w := ⟨j.ground,bw,stay,
    fun t h => test.check (.inr ⟨dir,rfl⟩) (l.le.trans h.1) (h.2.trans wT)⟩
  exact grant_lock f child ((life.paste col).paste donor) (fresh_run f test l g.latest inst)
    (.inl old) le_rfl (life.first.trans dt.le) bw met

end
end Gacs.Paper.Frontier.Stage
