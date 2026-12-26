module

public import Gacs.Paper.S17.ApertureHot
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

/-! §17.2. Any fresh Decay follows an actual joint rather than saturation or timeout. -/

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

/-- Trace a Decay flag to its actual first observed cause. A
new occupant on this strip never reaches the last Healing value
or the terminal ages of an old doomed member. Thus both sides
were unexposed at the causative read. -/
theorem StripOn.calm (f : funded j.s) (walls : zeros j x r a b)
    (start : a ≤ b) (short : b ≤ a+100000*j.s.high)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (marked : j.flagged (Seventeen.baseAt j.A x k) b = true) :
    ∃ z ∈ Set.Ico a b, member j.A (Seventeen.baseAt j.A x k) z ∧
      ¬anyExposed (Control.read (j.readControl (Seventeen.baseAt j.A x k) z)) := by
  let y := Seventeen.baseAt j.A x k
  have tested := g.inspect k (hi.trans_le r.inside)
  obtain ⟨z,w,d,aw,birth⟩ := restoration j.ground (j.protocol f).table tested
    (g.young k lo hi) le_rfl live ⟨a,⟨le_rfl,start⟩,g.empty k lo hi⟩
  have run : MemberRun j.A y w b := ⟨j.ground,birth.ordered,birth.held,fun _ e =>
    tested.check (.inl rfl) (aw.le.trans e.1) e.2⟩
  have m := run.live _ ⟨le_rfl,birth.ordered⟩
  have latent := (birth.born.issued m (j.protocol f).heal).1
  have fresh : j.flagged y w = false ∧ j.markLeft y w = markDelay :=
    mark_fresh (j.physical (atTime j.h z) y _ birth.born.1) latent m
  obtain ⟨s,date,v,act,head,_,_,why⟩ := j.immediate run
    (short.trans (add_le_add_left aw.le _)) fresh.1 (by rw [fresh.2];decide) marked
  have wv : w ≤ v := le_of_not_gt (fun h => act.stable _ h date.1 birth.started)
  have early := aw.le.trans wv
  have last := act.before.trans_le date.2
  refine ⟨v,⟨early,last⟩,head,?_⟩
  rcases why with ⟨_,_,full|⟨mark,old⟩⟩|⟨calm,_⟩
  · change loadAt j.fields ⟨Seventeen.baseAt j.A x k,v⟩ = healSpan at full
    have thin := g.load lo hi f walls early last.le head
    rw [full] at thin
    have limit : (stock j x r v).card ≤ r.R-r.L := by
      simpa [stock] using (Finset.card_filter_le (Finset.Ico r.L r.R)
        (fun n => member j.A (Seventeen.baseAt j.A x n) v))
    have width := r.middle (by have := g.L;omega) (by have := g.R;omega)
    unfold healSpan delta at thin
    unfold delta at width
    omega
  · have young := g.dry lo hi f early last.le head mark
    change j.s.U-2*j.s.Q < (stateRow j.r j.h x v k).age.val at old
    omega
  exact calm
end Chain
end Stage

end
end Gacs.Paper.Frontier
