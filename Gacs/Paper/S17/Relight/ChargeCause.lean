module

public import Gacs.Paper.S17.Relight.ChargePorts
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

/-! §17.2. Identify the only first losses available to the exterior. -/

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


namespace Urgent
variable (q : e.Urgent i v a b)
include q


variable {r : Rims j.s}

/-- At the first exterior loss, every interior-facing caller
except a late doomed Purge or hot decay is excluded by the
physical rear. Away from the faces only Finish is possible. -/
theorem charge_for (f : funded j.s) (lane : e.Lane r)
    (ext : flank (j:=j) r k) (date : t ≤ e.v)
    (seen : e.exterior r a t) (late : a+44*j.s.high ≤ t) {w : Time}
    (act : PhysicalRead j.A (Nineteen.place j.s e.y k) t w)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) w) :
    chargedFace (j:=j) r k (j.readControl (Nineteen.place j.s e.y k) t) := by
  let y := Nineteen.place j.s e.y k
  have at' : a ≤ t := le_self_add.trans late
  have m := seen k ext t ⟨at',le_rfl⟩
  have k₀ : (j.readControl y t).center.2.kind = .member := m
  rcases departure (j.physical (atTime j.h t) y _ act.called) m lost with
    done|⟨die,wait,why⟩
  · exact .inl done
  by_cases tip : lip (j:=j) r k
  case neg =>
    have ports := q.both_ports f lane.cover ext tip ⟨at',date⟩ seen
    rcases why with ⟨r,no,miss,_⟩|⟨_,r,g⟩
    · exact (no ((ports r).resolve_left (fun h => Control.purge_member _ k₀ miss (Or.inl ⟨k₀,h⟩)))).elim
    rcases ports r with endc|ok
    · exact (g.2.2 (Or.inl ⟨k₀,endc⟩)).elim
    exact (g.2.1 ok.1).elim
  obtain ⟨dir,edge⟩ : ∃ dir, mouth (j:=j) r k dir := by
    rcases tip.2 with yes|no
    · exact ⟨true,lane.l,lane.h,yes⟩
    exact ⟨false,lane.l,lane.h,no⟩
  have wall := q.rear_depth f lane.cover edge date seen late
  refine .inr ⟨dir,edge,die,wait,?_⟩
  rcases why with purge|⟨hot,side,g⟩
  · obtain ⟨side,blocked,absent,thin|old|final⟩ := purge
    · by_cases s : side = dir
      · subst side
        exact (wall.2.not_ge thin).elim
      have e : side = !dir := by revert s;cases side <;> cases dir <;> decide
      subst side
      exact (blocked wall.1).elim
    · exact (old k₀).elim
    exact .inl ⟨final.1,final.2,side,blocked,absent,Or.inr (Or.inr final)⟩
  by_cases s : side = dir
  · subst side; exact .inr ⟨hot,g⟩
  have e : side = !dir := by revert s;cases side <;> cases dir <;> decide
  subst side
  exact (g.2.1 wall.1.1).elim
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
