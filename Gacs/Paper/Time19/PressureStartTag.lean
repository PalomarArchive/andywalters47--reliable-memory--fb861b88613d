module

public import Gacs.Paper.Time19.PressureShape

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

theorem tagWake {e : Edit s} (wake : Control.Wake i e)
    (old : i.center.2.kind = .latent) (on : e.kind = .germ)
    (h : ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ →
      (i.side r).2.core.val.addr.val = e.core.val.addr.val + sign r → tagSpan (i.side r).2.core.val) :
    tagSpan e.core.val := by
  cases wake with
  | start => exact ⟨Nat.zero_le _,fun _ => rfl,Nat.one_pos⟩
  | hold => exact False.elim (Kind.noConfusion (old.symm.trans on))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from on))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from on))
  | expand r k z addr _ adjacent _ valid =>
    change k = .germ at on
    subst k
    have side := h r adjacent (valid.2.2.1.mp rfl) (by
      change ((front i).side r).addr.val = z.val + sign r
      rw [addr,Control.slot,sub_add_cancel])
    exact side

theorem properBirth (step : Follows i d) (old : i.center.2.kind = .latent) (on : d.kind = .germ)
    (h : ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ →
      (i.side r).2.core.val.addr.val = d.core.val.addr.val + sign r → proper (i.side r).2) :
    proper d := by
  have empty : ¬i.center.2.kind.live := fun h => h.2 old
  have live : d.kind ≠ .vac := on.trans_ne (by decide : Kind.germ ≠ .vac)
  have e : d.core.val = (change i).core.val := step.activation empty live
  apply complete.mpr
  constructor
  · rw [e]
    apply tagWake (change_latent _ step.clean old) old (step.kind.symm.trans on)
    intro r adjacent germ place
    rw [←e] at place
    exact (complete.mp (h r adjacent germ place)).1
  constructor
  · rcases step.bornEnds old on false with own|⟨see,germ,_,pos,eq⟩
    · rw [own]
    have m := (complete.mp (h false see germ pos)).2.1
    rw [eq]
    simp only [sign,Bool.false_eq_true,↓reduceIte] at pos
    omega
  rcases step.bornEnds old on true with own|⟨see,germ,_,pos,eq⟩
  · rw [own]
  have m := (complete.mp (h true see germ pos)).2.2
  rw [eq]
  simp only [sign,↓reduceIte] at pos
  omega
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
