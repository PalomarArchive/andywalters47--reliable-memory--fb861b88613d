module

public import Gacs.Paper.Uniform.LiveResult

/-! I → §19.5. Discharge the physical sizes used by the
served strip from the actual level, mailbox count, and the
same threshold that budgets the evaluator. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Twenty Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

def multiplier (s : Level) := Store.coefficient Access.fixed s.plan.h

theorem reservedLow (x : Sample) (u : utility x.s ≤ x.slots.utility) :
    Boot.fullWidth Access.Local x := by
  apply Boot.room_of Tips
  exact le_trans (Nat.le_add_right _ (Store.size x.s)) u

theorem reservedTape (x : Sample) (u : utility x.s ≤ x.slots.utility) :
    Table.size Access.Local ≤ Boot.available x :=
  (Nat.le_add_right _ _).trans (Access.ready x u)

theorem overheadPaid (s : Level) : overhead s ≤ utility s := by
  unfold utility Store.reserve
  rw [Store.width]
  change 1 + 5*Store.address s + (217 + 70*Store.digits s + 3*Store.wide s) ≤ _
  omega

variable {p : Plan} {m : ℕ} (v : Literal p m) (z : Sample)

structure Funded : Prop where
  sizes : z.slots = slots Access.fixed z.bottom
  count : mailCount z.bottom = m
  fund : Eleven.funded z.bottom.plan
  threshold : Fabric.threshold ((machine v).rules calls)
    (multiplier z.bottom) z.bottom.plan.h ≤ z.bottom.plan.R
  ready : calendarFee p.setup ≤ z.bottom.plan.R
  ample : 2^19 ≤ z.bottom.plan.K

namespace Funded
variable {v z} (b : Funded v z)
include b

theorem scalar : Fabric.affordable (multiplier z.bottom) z.bottom z.slots.utility := by
  rw [b.sizes]
  exact Access.enough z.bottom

theorem paid :
    length (machine v) z (multiplier z.bottom)+1 ≤ z.bottom.Q ∧
    3*time (machine v) z (multiplier z.bottom) ≤ z.bottom.Q :=
  Fabric.paid _ _ _ _ b.scalar b.fund b.threshold

theorem job : Job v z :=
  ⟨b.sizes,Boot.room _ z _ b.paid.1⟩

theorem side : (layout (machine v) z).reach < z.bottom.Q :=
  (fitsReach _ z _).trans_lt b.paid.1

theorem post : (layout (machine v) z).duration ≤ z.bottom.Q :=
  budget _ _ _ b.scalar b.fund b.threshold

theorem narrow : z.q < z.bottom.Q := by
  have u := b.side
  change _ + 3*z.q < _ at u
  omega

theorem shape (x : Sample) (e : x.s = z.bottom) : Shape m x := by
  have u := b.narrow
  change Binary.width z.s+z.slots.utility+(3+Store.wide z.bottom) < z.bottom.Q at u
  have l : z.slots.utility = utility z.s := by rw [b.sizes]; rfl
  rw [l] at u
  have a := overheadPaid z.s
  refine ⟨?_,?_,?_,?_⟩
  · change mailCount x.s = m
    rw [e,b.count]
  all_goals rw [e]; unfold Sample.s at u a; omega

theorem quarter :
    6*z.bottom.Q ≤ Eval.unit z.bottom ∧
    2 + 2*((p.setup+42)*z.bottom.Q) + 2*z.bottom.Q ≤ Eval.unit z.bottom := by
  let q : Visit := ⟨z.bottom,0,p.setup⟩
  have a : 6*q.legalPeriod + 5*q.code + 6*z.bottom.Q ≤ Eval.unit z.bottom := (q.phase b.ready).1
  exact ⟨by omega,(q.phase b.ready).2⟩

end Funded
end
end Gacs.Paper.Uniform.Live.Desk

