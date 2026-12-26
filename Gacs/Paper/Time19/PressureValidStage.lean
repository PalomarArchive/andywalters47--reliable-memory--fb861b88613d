module

public import Gacs.Paper.Time19.PressureBackTriple

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

def validStage (x : Cell s) :=
  x.stageStart.val + s.plan.R ≤ x.stageEnd.val ∧ x.stageStart.val ≤ x.age.val ∧
    x.age.val ≤ x.stageEnd.val

theorem validWake {e : Edit s} (wake : Control.Wake i e)
    (old : i.center.2.kind = .latent) (on : e.kind = .germ)
    (h : ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ → (i.side r).2.sprout.wish (!r) = .germ →
      (i.side r).2.core.val.addr.val = e.core.val.addr.val + sign r → validStage (i.side r).2.core.val) :
    validStage e.core.val := by
  cases wake with
  | start => exact ⟨by simp [Control.germStart,Control.seedCell,stageUntil,zeroAge],le_rfl,Nat.zero_le _⟩
  | hold => exact False.elim (Kind.noConfusion (old.symm.trans on))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from on))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from on))
  | expand r k z addr valid_ adjacent _ valid =>
    change k = .germ at on
    subst k
    have order := (valid_.resolve_right (by rintro ⟨g,same,_⟩; cases g <;> cases r <;> exact Kind.noConfusion same)).2
    have side := h r adjacent (valid.2.2.1.mp rfl) order.2.1 (by
      change ((front i).side r).addr.val = z.val + sign r
      rw [addr,Control.slot,sub_add_cancel])
    exact side

theorem validStep (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (good : proper i.center.2) (past : validStage i.center.2.core.val) :
    validStage d.core.val := by
  obtain ⟨-,start,stop⟩ := captured step old on
  have age := (readout step old on).2.1
  have lo := advances (i:=i) old
  have hi := advance (i:=i) old
  unfold validStage at past ⊢
  rw [start,stop,age]
  by_cases next : i.center.2.core.val.age.val = i.center.2.core.val.stageEnd.val
  · obtain ⟨a,b⟩ := Fourteen.duration _ old next
    rw [a,b]
    have pay := Nat.le_mul_of_pos_right s.plan.R good.2.2.1
    have strong := (Fourteen.stage_positive _ good.2.2.1).1
    omega
  have same : stageUpdate i.center.2.core.val = i.center.2.core.val :=
    ite_eq_right (fun h => next h.2)
  rw [same];omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
