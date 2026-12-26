module

public import Gacs.Paper.Time19.PressureStampStep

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
variable {f : ℕ → ℕ}

theorem stampWake (large : 400000000 ≤ s.plan.R) {e : Edit s} (wake : Control.Wake i e)
    (old : i.center.2.kind = .latent) (on : e.kind = .germ)
    (h : ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ → (i.side r).2.sprout.wish (!r) = .germ →
      (i.side r).2.core.val.addr.val = e.core.val.addr.val + sign r → alignedStamp f (i.side r).2.core.val) :
    alignedStamp f e.core.val := by
  cases wake with
  | start =>
      change Stamp.roll s.plan.R 0 ⟨0,0+s.plan.R*1,1⟩ = Stamp.series s.plan.R f 0
      rw [Stamp.series]
      have p : 0 ≠ 0+s.plan.R*1 := by omega
      rw [Stamp.roll,ite_eq_right p];simp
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

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
