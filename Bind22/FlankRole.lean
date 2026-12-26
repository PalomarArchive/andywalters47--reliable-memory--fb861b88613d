module

public import Mine.NearFull
public import Zero22.Rims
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

/-! What the outside of an opening gives by membership alone (`heldFlanks`), without a bound on its ages (`planted`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c t u v x y z T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

theorem held_of_planted (seen : e.planted r a T) : e.heldFlanks r a T := fun k fl u hu => (seen k fl u hu).1

section
variable (q : e.Urgent i v c b)
include q

theorem Urgent.held_standing (cover : e.nearClear r) (g : flank (j:=j) r k) (h : t ∈ Set.Icc c e.v)
    (seen : e.heldFlanks r c t) : MemberRun j.A (Nineteen.place j.s e.y k) c t :=
  ⟨j.ground,h.1,fun _ date => seen _ g _ date,fun _ date => q.tested g.1 (cover _ g.1 g.2) date.1 (date.2.trans h.2)⟩

theorem Urgent.held_joint (f : funded j.s) (cover : e.nearClear r)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k)
    (date : t ∈ Set.Icc c e.v) (seen : e.heldFlanks r c t) : joint j.A e.y t k := by
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  have main := q.held_standing cover l date seen
  have peer := q.held_standing cover h date seen
  rw [← (j.pitch_next e.y k).1] at peer
  have ne : ¬endCell true (j.occupant (Nineteen.place j.s e.y k) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
    rw [index,q.still_at f l.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; omega)]
    omega
  have jnt := q.bond f l.1 main peer ne
  unfold Gap15.neighborsAt at jnt
  rw [(j.pitch_next e.y k).1] at jnt
  exact jnt
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
