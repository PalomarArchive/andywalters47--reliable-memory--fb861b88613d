module

public import Gacs.Paper.S17.GateRelay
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

/-! §17.2. A one-register update is enough to transmit
authorization. Separate the per-site logic from the clock count. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}



def authorizes (j : Stage p d) (x : ℤ) (k : ℕ) (r : Bool) (n : ℕ) (t : Time)
    (v : j.L.S → Control.Gate.Timer) :=
  Control.Gate.eligible (eye j x k r n t) (slot j v (pointAt j x k r n) t)

namespace Duel
variable (q : Duel j x k a b)
include q


variable {v : j.L.S → Control.Gate.Timer}

/-- Charging begins at the rank deadline, irrespective of the
initial meter values. A paid contact has to remain present through
the 266-dwell tail for the nondecaying test. -/
theorem begins (r : Bool) (l : n ≤ 20) (flow : followsMeter j v)
    (after : rankAt j a n ≤ t) (paid : t+266*j.s.high ≤ b) :
    authorizes j x k r n t v := by
  induction n generalizing t with
  | zero => exact q.trigger r _ after paid
  | succ n ih =>
    have end₀ : t ≤ b := le_self_add.trans paid
    have early : a ≤ rankAt j a n := le_self_add.trans rank_after
    rw [rank_succ] at after
    have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
    have run := (q.life _ on).during early (le_self_add.trans after) end₀
    obtain ⟨u,au,ut,_,out⟩ := run.latest after
    have prev := ih (by omega) au ((add_le_add_left ut.le _).trans paid)
    have time : u ∈ Set.Icc a b := ⟨early.trans au,ut.le.trans end₀⟩
    have eq := flow (pointAt j x k r n) u _ out
      (run.live u ⟨au,ut.le⟩) (run.live t ⟨le_self_add.trans after,le_rfl⟩)
      (fun d => (q.view_sides r (by omega : n ≤ 42) time d).1)
    have nonzero : 0 < (v (j.h (pointAt j x k r n) t)).val := by
      change 0 < (v (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).val
      rw [eq]
      unfold authorizes eye at prev
      simp only [Control.Gate.clock,Control.Gate.charge,prev,decide_true,ite_true]
      unfold Control.Gate.limit
      omega
    refine q.relay r l _ ?_ (rank_succ.trans_le after) end₀
    have pos := (q.arm r (by omega : n < 44) time).1
    have rev := j.opposite_pitch (pointAt j x k r n) (!r)
    rw [pos,Bool.not_not] at rev
    change 0 < (v (j.h (Gap15.near j.A (pointAt j x k r (n+1)) r) t)).val
    rwa [rev]

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

