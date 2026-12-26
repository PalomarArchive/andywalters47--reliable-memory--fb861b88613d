module

public import Middle22.Quick
public import Mine.TracesCall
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

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {z a t w : Time}

/-- The read that marked a member that was cold at z and is marked at t. -/
theorem mark_cause55 (run : MemberRun j.A x a t) (az : a ≤ z) (zt : z ≤ t)
    (short : t ≤ a+((3090000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (load : ∀ w ∈ Set.Icc z t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (dry : ∀ w ∈ Set.Icc z t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (cold : (j.fields.repair (j.h x z)).decaying = false)
    (hot : (j.fields.repair (j.h x t)).decaying = true) :
    ∃ o r, PhysicalRead j.A x o r ∧ r ∈ Set.Ioc z t ∧ ¬anyExposed (readAt j.fields x o) ∧
      higherLive (readAt j.fields x o) := by
  by_contra! none
  have part := run.during az zt le_rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x part.first
  have all (i : ℕ) (h : i ≤ g.n) : (j.fields.repair (j.h x (g.date i))).decaying = false := by
    induction i with
    | zero => rw [g.first]; exact cold
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      have o := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact o
      obtain ⟨w,hit,agree,mark⟩ := repair_step g part h eq
      have date : g.date i ∈ Set.Icc z t := ⟨(g.point prev).1,(g.point prev).2.1⟩
      have strict : z < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have safe := dry _ date
      have l := load _ date
      have c := delay_left55 (run.until (az.trans date.1) date.2)
        (date.2.trans short) timer
      rw [←agree] at l o c safe
      have call := quiet_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (fun k => none w _ hit ⟨strict,(g.point h).2.1⟩ k.1 k.2.1) (by omega)
      rw [mark] at call
      exact call
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact Bool.noConfusion (fin.symm.trans hot)

end Stage
end
end Gacs.Paper.Frontier
