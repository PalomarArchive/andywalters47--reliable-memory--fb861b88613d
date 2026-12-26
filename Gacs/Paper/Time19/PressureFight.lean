module

public import Gacs.Paper.Time19.PressureGoal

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

theorem dwarf.dwarfed (h : dwarf L a) (large : L ≤ b.size.val) : dwarfed a b :=
  ⟨h.1,h.2.trans_le (sizeRank_mono large)⟩

theorem weaker (small : lower r L a b) (positive : b.kind = .germ)
    (grows : gGrowing b.toCell) (large : L ≤ b.size.val) (chosen : b.dominant = true) :
    gLess r a b := by
  have up : sizeRank L ≤ sizeRank b.size.val := sizeRank_mono large
  rcases small with t|⟨p,d|⟨y,t|⟨t,k⟩⟩⟩
  · exact ⟨positive,grows,Or.inl t⟩
  · exact (between_germs r a b p positive).mpr
      ⟨grows,.inr (d.dwarfed large),.inl (d.dwarfed large).larger⟩
  · exact (between_germs r a b p positive).mpr ⟨grows,.inl y,.inl (t.trans_le up)⟩
  · refine (between_germs r a b p positive).mpr ⟨grows,.inl y,?_⟩
    by_cases l : larger a b
    · exact .inl l
    · exact .inr ⟨k,chosen,not_lt.mpr (t.trans up)⟩

namespace Backed
variable (h : Backed i r L)
include h

theorem beyond : gLess r (i.side (!r)).2.sprout (i.side r).2.sprout :=
  weaker h.flank h.donor h.grows h.large h.winning

theorem active (g : i.center.2.kind = .germ) :
    offCount i.center.2.sprout ∨ dwarfed i.center.2.sprout (i.side r).2.sprout := by
  rcases (h.atGerm g).2.2.2 with t|⟨_,d|k⟩
  · have e : i.center.2.sprout.kind = .germ := g
    rw [e] at t
    exact False.elim (Nat.lt_irrefl _ t)
  · exact .inr (d.dwarfed h.large)
  exact .inl k.1

theorem rival (g : i.center.2.kind = .germ) : Control.rival i := by
  obtain ⟨_,age,fit,smaller⟩ := h.atGerm g
  refine ⟨r,?_,fit.1.1.trans h.ink.symm,.inl h.meet⟩
  exact ⟨g,h.wish,h.creating,h.lives,h.active g,age.imp id fun d => d.dwarfed h.large,⟨⟨fit.1.2,h.reserve⟩,fit.2⟩,
    weaker smaller h.donor h.grows h.large h.winning,h.beyond⟩

theorem death (call : Follows i d) (g : i.center.2.kind = .germ) :
    match Fourteen.next i.center.2.death with
    | none => d.kind = .latent
    | some w => d.kind = .germ ∧ d.death = w := by
  have starts : i.center.2.kind.live := by rw [g];decide
  have pay : Control.charged i := Or.inr (Or.inl (h.rival g))
  have remains : ¬ending i := fun t => (h.atGerm g).1.ne t.1
  have act : change i = living i :=
    by rw [change,ite_eq_right starts.1,ite_eq_right starts.2]
  obtain ⟨q,eq⟩ := call.on (call.remains starts)
  rw [act,living,timerOut,ite_eq_left pay] at eq
  cases z : Fourteen.next i.center.2.death with
  | none =>
    rw [z] at eq
    rw [eq,put_kind]
    rfl
  | some w =>
    rw [z] at eq
    change d = put (Control.assembled i (if ending i then finish i w else proceed i w)) q at eq
    rw [ite_eq_right remains] at eq
    rw [eq,put_kind,put_death]
    exact ⟨g,rfl⟩

end Backed

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
