module

public import Gacs.Paper.S17.GateWitness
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

/-! §17.2. Pay accurate arrival times of signed, directed pins at
the actual observation endpoints.  -/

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



def slot (j : Stage p d) (v : j.L.S → Control.Gate.Timer) (y : ℤ) (t : Time) :
    Ten.Input Control.Gate.Timer :=
  ⟨v (j.h y t),fun r => v (j.h (Gap15.near j.A y r) t),(j.readControl y t).adjacent⟩

/-- The dense-read part of §14.23, derived from the concrete
control step in GateMeter. -/
def followsMeter (j : Stage p d) (v : j.L.S → Control.Gate.Timer) :=
  ∀ x u z, Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B (atTime j.h u) x) z →
    member j.A x u → (j.cell z).2.kind = .member → (∀ r, (j.readControl x u).adjacent r) →
    v z = Control.Gate.clock (j.readControl x u) (slot j v x u)

def rankAt (j : Stage p d) (a : Time) (n : ℕ) :=
  earlierPin j.M a n

namespace Duel
variable (q : Duel j x k a b)
include q


/-- The actual sign and rank at a reading once all transmissible
wrong signs expired. -/
theorem earlier_sign (r : Bool) (l : n ≤ 20)
    (when₀ : rankAt j a n ≤ t) (z : t ≤ b) :
    let m := (signal j x k r n t).center
    (points m.frozen r ∧ m.raise = resolve j x k a r) ∧
      Fourteen.height m.frozen = n+1 :=
  early_arrival (q.measured_front r) _ l t when₀ z

omit q in
/-- All dates in the earlier signed interval are late enough to
test both depths and both sensors. -/
theorem rank_after : a+46*j.s.high ≤ rankAt j a n := by
  have r₀ : a+46*j.s.high ≤ sweepTime j.M a 20 := by
    change a+46*j.s.high ≤ a+(↑(20:ℕ):Time)*((↑(coolTime+1:ℕ)+1:Time)*j.s.high)
    rw [←mul_assoc,show coolTime=128 by decide]
    norm_num
    gcongr
    norm_num
  exact r₀.trans le_self_add

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

