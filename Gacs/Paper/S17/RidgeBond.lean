module

public import Gacs.Paper.S17.RidgePieces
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

/-! §17.2. The protected exterior still has its ordinary joints. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Consecutive exterior positions on the same side remain a joint
at every tested date, including the actual purge date. -/
theorem ridge_joint (f : funded j.s) (cover : e.contained r)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    joint j.A e.y t k := by
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  have main := q.standing cover l date seen
  have peer := q.standing cover h date seen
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

/-- Two dwells of the persistent joint replace any check of
commands left over from before the attempted recovery. -/
theorem ridge_old (f : funded j.s) (cover : e.contained r)
    {u z : Time} (lo : a ≤ u) (ready : u ≤ z) (stop : t ≤ e.v)
    (room : u+2*j.s.high ≤ t) (seen : e.planted r a t)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k) :
    j.earlierBond e.y k u z t := by
  have now : u ≤ t := le_self_add.trans room
  have kept (w : Time) (uw : u ≤ w) (wt : w ≤ t) : joint j.A e.y w k :=
    q.ridge_joint f cover on outside ⟨lo.trans uw,wt.trans stop⟩
      (fun n g h d => seen n g h ⟨d.1,d.2.trans wt⟩)
  exact ⟨u,⟨le_rfl,ready⟩,(seen k ⟨by omega,by omega⟩ u ⟨lo,now⟩).1,
    (seen (k+1) ⟨on,by omega⟩ u ⟨lo,now⟩).1,kept u le_rfl now,
    Or.inr (fun w h => kept w h.1 (h.2.le.trans room))⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
