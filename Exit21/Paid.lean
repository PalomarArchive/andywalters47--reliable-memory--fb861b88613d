module

public import Gacs.Paper.Frontier.DuetStockConversion

/-! Classify the physical loss of a member at the actual held read.
No restriction is imposed on the age of a surviving member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 800000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {t u a b : Time} {r : Bool}

def PaidExit (j : Stage p δ) (x : ℤ) (u : Time) :=
  ∀ ⦃t⦄, PhysicalRead j.A x u t → ¬Seventeen.member j.A x t →
    j.dieLeft x u = 1 ∧ ¬braced (Seventeen.neighborsAt j.A x u)

theorem exit_kind (here : Seventeen.member j.A x u) (read : PhysicalRead j.A x u t)
    (gone : ¬Seventeen.member j.A x t) :
    (Control.ending (j.readControl x u) ∧
      (Control.cells (j.readControl x u)).center.doomed = true) ∨
    (j.dieLeft x u = 1 ∧ ¬braced (Seventeen.neighborsAt j.A x u)) := by
  rcases Seventeen.departure (j.physical (atTime j.h u) x _ read.called) here gone with
    finish|⟨hot,wait,bill⟩
  · exact .inl finish
  refine .inr ⟨final_bill (j:=j) (x:=x) (u:=u) hot wait,?_⟩
  intro supported
  apply no_call (i:=j.readControl x u) here supported
  rcases bill with purge|kill
  · exact .inr (.inr (.inl purge))
  exact .inr (.inr (.inr (.inl kill)))

theorem paid_young (here : Seventeen.member j.A x u)
    (young : Cradle.Splice.posAge j x u < j.s.U-1) : j.PaidExit x u := by
  intro t read gone
  exact (exit_kind here read gone).resolve_left (fun h => young.ne h.1.1)

/-- An installation at a starts a new real death timer. The outgoing
read cannot precede that switch. Charge at its own input date. -/
theorem paid_duration (f : funded j.s)
    (birth : Ingress j.A x u a r) (start : switch j.A.h x a)
    (before : a < b) (lost : switch j.A.h x b) (gone : ¬Seventeen.member j.A x b)
    (test : ∀ z ∈ Set.Icc a b, guard j.M j.h x z true)
    (old : ∀ z ∈ Set.Ico a b, Seventeen.member j.A x z)
    (safe : ∀ z ∈ Set.Ico a b, j.PaidExit x z) :
    ∃ w, a+260*j.s.high < w ∧ w < b ∧ PhysicalRead j.A x w b ∧
      j.dieLeft x w = 1 ∧ MemberRun j.A x a w := by
  obtain ⟨w,step,_⟩ := outgoing before (test _ ⟨before.le,le_rfl⟩) lost old
  have aw : a ≤ w := le_of_not_gt (fun e => step.stable a e before start)
  have due := (safe w ⟨aw,step.before⟩ step gone).1
  have run : MemberRun j.A x a w := ⟨j.ground,aw,
    fun _ z => old _ ⟨z.1,z.2.trans_lt step.before⟩,
    fun _ z => test _ ⟨z.1,z.2.trans step.before.le⟩⟩
  have live := old a ⟨le_rfl,before⟩
  have latent := (birth.issued live (j.protocol f).heal).1
  have initial : j.dieLeft x a = 264 :=
    birth_meter (j.physical (atTime j.h u) x _ birth.1) latent live
  exact ⟨w,last_margin run initial.ge due,step.before,step,due,run⟩

end
end Gacs.Paper.Frontier.Stage
