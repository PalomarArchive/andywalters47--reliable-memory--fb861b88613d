module

public import Mine.RefillLoss
public import Gacs.Paper.S17.DieBudget
public import Gacs.Paper.S17.Relight.ChargeDepth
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

/-! A refilled member with 21 linked members behind it is never lost through a thin side:
its Die timer outlasts the 42 dwells that Watch needs to learn the real depth. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t w : Time}

/-- The last call of an armed Die leaves one tick. -/
theorem last_tick (dying : (j.readControl x t).center.2.death.dying = true)
    (one : (j.readControl x t).center.2.death.wait.val = 1) : j.dieLeft x t = 1 := by
  change (j.cell (j.A.h x t)).2.death.dying = true at dying
  change (j.cell (j.A.h x t)).2.death.wait.val = 1 at one
  simp [dieLeft,Fourteen.left,dying,one]

/-- A member that was not dying at date a cannot be lost before 42 dwells. -/
theorem slow_death (run : MemberRun j.A x a t)
    (awake : (j.cell (j.A.h x a)).2.death.dying = false)
    (dying : (j.readControl x t).center.2.death.dying = true)
    (one : (j.readControl x t).center.2.death.wait.val = 1) : a+42*j.M.P.upper ≤ t := by
  by_contra! short
  have spent := j.depth_credit run short
  have full := j.no_announcement awake
  rw [last_tick dying one] at spent
  omega

/-- Refilled member with a nonfatal load and an intact rear. It is lost only at its own Finish,
or marked and open again after an earlier covered read of a higher load. -/
theorem backed_loss {side : Bool} (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (awake : (j.cell (j.A.h x a)).2.death.dying = false)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (back : Backing j.portal j.h x side a t)
    (rear : ((localView j.portal j.h x t).side side).kind = .member)
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (Control.ending (j.readControl x t) ∧
      (Control.cells (j.readControl x t)).center.doomed = true) ∨
    ((j.readControl x t).center.2.decaying = true ∧
      Control.unsheltered (Control.cells (j.readControl x t)) (!side) ∧
      ∃ v r, PhysicalRead j.A x v r ∧ r ∈ Set.Ioc a t ∧
        ¬anyExposed (readAt j.fields x v) ∧ Fourteen.higher (readAt j.fields x v)) := by
  have m := run.live t ⟨run.first,le_rfl⟩
  have k₀ : (j.readControl x t).center.2.kind = .member := m
  obtain ⟨line,first,links⟩ := back.support
  have sees := ((links 0 (by decide)).2 t run.first le_rfl).1.1
  rw [first] at sees
  have held : supportsAt (Control.cells (j.readControl x t)) side :=
    ⟨⟨sees.1.1,sees.1.2⟩,fun _ => rear⟩
  rcases departure (j.physical (atTime j.h t) x _ act.called) m lost with done|⟨dying,one,why⟩
  · exact .inl done
  have late := slow_death run awake dying one
  have deep := back.deep j.writesFace late le_rfl
  rcases why with ⟨s,blocked,_,thin|kind|final⟩|⟨hot,s,open'⟩
  · by_cases eq : s = side
    · exact (blocked (by rw [eq]; exact held)).elim
    have ne : (!s) = side := by cases s <;> cases side <;> simp_all
    rw [ne] at thin
    change delta < ((j.readControl x t).center.2.depth side).val at deep
    exact (thin.not_gt deep).elim
  · exact (kind k₀).elim
  · exact (dry t ⟨run.first,le_rfl⟩ final).elim
  right
  have eq : s = !side := by
    by_contra ne
    have same : s = side := by cases s <;> cases side <;> simp_all
    rw [same] at open'
    exact open'.2.1 held.1
  refine ⟨hot,eq ▸ open',?_⟩
  by_contra! calm
  have cold := refill_hold run short load old timer dry
    (fun v r hit date shut high => calm v r hit date shut high)
  exact Bool.noConfusion (cold.symm.trans hot)

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.backed_loss
