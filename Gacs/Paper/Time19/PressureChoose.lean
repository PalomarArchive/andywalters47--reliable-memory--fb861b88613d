module

public import Gacs.Paper.Time19.PressureFight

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
variable {s : Level} {i : Input (Control.S s)} {r : Bool} {L : ℕ}
  {a b : Sprout s} {d : D s}

namespace Backed
variable (h : Backed i r L)
include h

theorem grant : gOrder i r := ⟨h.donor,h.wish,⟨h.lives,h.creating⟩,h.tone.trans h.ink.symm,.inl h.meet⟩

theorem preference : prefer i = receive i r .germ (germStart i) := by
  have ng (q : Bool) : ¬Seventeen.offer (read i) q := by
    intro old
    have e : (i.side q).2.sprout.wish (!q) = .member := old.2.1
    rcases h.orders q with a|a <;> exact Kind.noConfusion (a.symm.trans e)
  have ex (q g : Bool) : ¬extRequest i q g := by
    intro old
    have e : (i.side q).2.sprout.wish (!q) = Fourteen.ext g (!q) := old.2.2.2.1
    rcases h.orders q with a|a <;> cases g <;> rw [a] at e <;> contradiction
  have nx (q g : Bool) : ¬dueExt i q g := fun old => ex q g old.1
  simp only [prefer,ng,↓reduceDIte,Control.other_quiet i ex,Control.plainOther,nx,↓reduceIte]
  cases r
  · apply ite_eq_left
    exact ⟨h.grant,fun bad => no_mutual false _ _ ⟨h.beyond,bad.2⟩⟩
  rw [ite_eq_right (fun z => z.2 ⟨h.grant,h.beyond⟩),ite_eq_left h.grant]

theorem inbound : Control.slot i r ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
  have ⟨l,u⟩ := h.room
  change (i.side r).2.sprout.addr.val - sign r ∈ _
  rw [Set.mem_Ico]
  cases r <;> simp only [germEnd,sign,Bool.false_eq_true,↓reduceIte] at l u ⊢ <;> omega

theorem install (call : Follows i d) (g : i.center.2.kind = .latent) :
    ∃ addr : Address s, (i.side r).2.core.val.addr.val = addr.val + sign r ∧
      (i.side r).2.kind = .germ ∧
      d.core.val = animate i.center.2.core.val (i.side r).2.core.val .germ addr ∧
      siblings d.core.val (i.side r).2.core.val r := by
  have compat : Fourteen.compatible ((cells i).side r) r .germ := by
    have z : ((cells i).side r).kind = .germ := h.donor
    simp [Fourteen.compatible,z,Kind.live]
  let addr : Address s := ⟨Control.slot i r,h.inbound⟩
  let child := animate (cells i).center ((cells i).side r) .germ addr
  have valid : Twelve.legal child.toHead ∧ Fourteen.compatible ((cells i).side r) r .germ :=
    ⟨trivial,compat⟩
  let born : Edit s := ⟨⟨child,valid.1⟩,fresh p₁,loaded _,0⟩
  have sel : prefer i = born := by
    rw [h.preference,receive,ite_eq_left h.meet,dite_eq_left h.inbound]
    exact dite_eq_left valid
  have live : born.kind ≠ .vac := fun k => Kind.noConfusion k
  have ch : change i = born := by
    rw [change,ite_eq_right (by rw [g];decide),ite_eq_left g,dormant,sel,ite_eq_right live]
  have k : ¬i.center.2.kind.live := by rw [g];decide
  have same : d.core.val = (change i).core.val :=
    call.activation k (by rw [call.kind,ch]; exact live)
  rw [ch] at same
  have e : (i.side r).2.core.val.addr.val = addr.val + sign r :=
    (sub_add_cancel _ _).symm
  rw [same]
  exact ⟨addr,e,h.donor,rfl,(animation _ _ r e compat).1⟩

end Backed
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
