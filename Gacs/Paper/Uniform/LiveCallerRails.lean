module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCallerIdle

/-! §19.12. Retain both Hold and Util rails on ordinary idle calls. At the paid closing call copy exactly the old Hold pair to Util, regardless of all mail routing decisions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


theorem keep (i : Ten.Input View) (o : Orders) (m : ℕ)
    (stored : Live.Ribbon.stored m = true) (r : Systematic.quiet o m) :
    copyLane i o m = i.center.old.narrow m := by
  simp [copyLane,weave,visible,merge,mirror,r.1,r.2,stored,actBit,screen]

theorem copied (i : Ten.Input View) (o : Orders) (j : Bool)
    (r : Systematic.quiet o (Slot.box Slot.util j)) :
    copyLane i (finish o) (Slot.box Slot.util j) = i.center.old.narrow (Slot.box Slot.hold j) := by
  have a : (finish o).move (Slot.box Slot.util j) = none := r.1
  have b : (finish o).action (Slot.box Slot.util j) = .copy (none,Slot.box Slot.hold j) := by
    cases j <;> rfl
  have stored : Ribbon.stored (Slot.box Slot.util j) = true := by cases j <;> decide
  have shared : sharedSlot (Slot.box Slot.util j) = true := by cases j <;> decide
  simp [copyLane,weave,visible,merge,mirror,a,b,stored,shared,actBit,screen,copyShown,absent]
  cases j <;> rfl

theorem cleanUtil (s : Level) (i : Ten.Input View) (j : Bool) :
    Systematic.quiet (route s i) (Slot.box Slot.util j) :=
  Prod.mk.inj (Rest.spares s i false false j)

theorem cleanHold (s : Level) (i : Ten.Input View) (j : Bool) :
    Systematic.quiet (route s i) (Slot.box Slot.hold j) := by
  have a : ∀ k, Slot.hold ≠ Slot.retrieved k := by intro k;cases k <;> decide
  have b : ∀ k, Slot.hold ≠ Slot.received k := by intro k;cases k <;> decide
  unfold route
  exact Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ Slot.hold j (by decide) a b)

variable (cfg : Live.Config) (run : Need → Rows) (mode : cfg.mode = .guarded)
    (member : i.center.head.member = true) (rest : Rest.idleAge s i.center.head.age)
variable (fee : calendarFee cfg.setup ≤ s.plan.R)
include mode member rest fee

theorem before (march j : Bool) {same : Bool} :
    let b := (issueWith run s cfg i false march same).mail.narrow
    b (Slot.box Slot.util j) = i.center.old.narrow (Slot.box Slot.util j) ∧
    b (Slot.box Slot.hold j) = i.center.old.narrow (Slot.box Slot.hold j) := by
  dsimp only
  rw [idle cfg mode member rest fee _ _ _ _ (by cases j <;> decide),idle cfg mode member rest fee _ _ _ _ (by cases j <;> decide)]
  exact ⟨keep _ _ _ (by cases j <;> decide) (cleanUtil s i j),
    keep _ _ _ (by cases j <;> decide) (cleanHold s i j)⟩

theorem transfer (march j : Bool) {same : Bool} :
    (issueWith run s cfg i true march same).mail.narrow (Slot.box Slot.util j) =
      i.center.old.narrow (Slot.box Slot.hold j) := by
  rw [idle cfg mode member rest fee _ _ _ _ (by cases j <;> decide)]
  exact copied i _ j (cleanUtil s i j)


end
end Gacs.Paper.Uniform.Live.Caller

