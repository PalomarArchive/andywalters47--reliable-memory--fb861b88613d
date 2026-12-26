module

public import Gacs.Paper.S17.Relight.SpreadRow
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

/-! §17.2. Local recovery from physical seed spacing, including arbitrary earlier loss. -/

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



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- Obtain a watched and age-screened interval for the propagation.
The initial positions may be occupied or empty without restriction. -/
theorem interval (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (later : v+45490*j.s.high ≤ u) (last : t ≤ v+60000000*j.s.high)
    (held : keep j e.y (purged j.A u) t) :
    StripOn j e.y (purged j.A u) t := by
  refine ⟨Slow.watch q.hit q.room (le_self_add.trans later) last,held,?_⟩
  intro k on z c₀ c₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big on ⟨begin₀.trans c₀,c₁.trans last⟩ other live)

/-- A single such interval suffices to discharge recovery at the
original physical location. No global bound on damage histories
has been used. -/
theorem reached : Target := by
  intro p d j e i n v a b u q f init big later first done last supply held ends
  have base : first = v+51190*j.s.high := by
    change u+5700*j.s.high = _
    rw [later,add_assoc,←add_mul]; norm_num
  have later := later.ge
  have strip := interval q f init big later last held
  have floor : v+200*j.s.high ≤ first :=
    watch_ready (j:=j) (le_self_add.trans later)
  have ready : v+200*j.s.high ≤ done :=
    floor.trans (le_self_add.trans (le_self_add.trans le_self_add))
  refine ⟨done,ready,last,?_,.inr fun k on m ad w h => ?_⟩
  swap
  · rw [←base] at m ad h
    exact held k on _ ⟨le_rfl,h.1.trans (h.2.trans le_self_add)⟩ ⟨m,ad⟩ w ⟨h.1,h.2.trans le_self_add⟩
  intro t h
  have bt := (q.land.drySide.le.trans le_self_add).trans (ready.trans h.1)
  exact q.land.one_period f q.core q.room ⟨bt,h.2.le.trans last⟩
    (strip.row f supply h.1 h.2.le) (ends _ h)

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
