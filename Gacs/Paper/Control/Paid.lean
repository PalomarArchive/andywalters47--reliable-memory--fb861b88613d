module

public import Gacs.Paper.Control.Ancestry

/-! The paid passive wait and the positive Healing transfer used by 14.18. The arbitrary offered explanation in Gap15.HealCalls is proved to be the actual chosen side. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s} {e : Edit s}

/-- If a sleeper remains dormant the switch holds a loaded delay or performs one paid wait step. -/
theorem Wake.waited (w : Wake i e) (k : e.kind = .latent) :
    e.passive = loaded _ ∨ e.passive = (waitStep true i.center.2.passive).2 := by
  cases w with
  | hold w p => exact p
  | start => exact False.elim (Kind.noConfusion (show Kind.germ = .latent from k))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .latent from k))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .latent from k))
  | expand _ _ _ _ _ _ _ c => exact False.elim (c.1.2 k)

/-- The passive delay is freshly loaded on a new latent, and may advance only on a sleeper. -/
theorem Follows.pays (a : Follows i d) (k : d.kind = .latent) :
    d.passive = loaded _ ∨ (i.center.2.kind = .latent ∧
      ∃ b, d.passive = (waitStep b i.center.2.passive).2) := by
  have l : d.kind ≠ .vac := by simp [k]
  by_cases h : i.center.2.kind = .vac
  · exact .inl (a.fresh h l).2.2.1
  by_cases b : i.center.2.kind = .latent
  · have u := (change_latent i a.clean b).waited (a.kind.symm.trans k)
    obtain ⟨x,rfl⟩ := a.on l
    rw [put_passive]
    exact u.imp id (fun v => ⟨b,true,v⟩)
  exact .inl (a.retired ⟨h,b⟩ k)

/-- The strength comparison identifies the actual Member parent, even on ties. -/
theorem unique_parent (u : Input (Actor s)) {j k : Bool}
    (p : nonGermLess u j) (l : (u.side j).kind.live)
    (q : armLess u k) (m : (u.side k).kind.live) : j = k := by
  cases j <;> cases k
  · rfl
  · exact False.elim (unique_arm u l.1 m.1 ⟨p.arm,q⟩)
  · exact False.elim (unique_arm u m.1 l.1 ⟨q,p.arm⟩)
  rfl

/-- Every candidate Member explanation is the actual eligible paid bid. It copied one
more Healing unit than the issuing donor had in that input. -/
theorem Follows.heal (a : Follows i d) (k : d.kind = .member) (j : Bool)
    (h : explains (front i) d.repair.toCell (Control.nongerm (front i)) j) :
    reviver (read i) j i.center.2.passive = .animate ∧
    d.repair.healing = revivedCount (read i) j i.center.2.passive := by
  have l : i.center.2.kind = .latent := ((animate_iff _ _).mp h.2.1).2.1
  obtain ⟨g,q,t,w,r⟩ := (change_latent i a.clean l).member_read l (a.kind.symm.trans k)
  have m : ((front i).side g).kind = .member := q.1.1
  have y : ((front i).side g).kind.live := by simp [m,Kind.live]
  have e : g = j := unique_parent (front i) q.2.2.1 y h.1.1 h.2.2.2.1.2.1
  subst g
  have u := (reviver_iff (read i) j i.center.2.passive).mpr ⟨q,l,t,w⟩
  refine ⟨u,?_⟩
  rw [revivedCount,dite_eq_left ⟨q,u⟩]
  obtain ⟨x,rfl⟩ := a.on (by simp [k])
  rw [put_repair,r]
  rfl

def sleeper (r : Rates s) (h : History ℤ (S s)) : Gap15.Dormant (scene r h) p₁ where
  wait v := v.2.passive
  hidden v l := ⟨fun k => Kind.noConfusion (l.symm.trans k),l⟩
  update := by
    rintro _ _ ⟨i,rfl,a⟩ k
    exact (follows a).pays k

/-- The dormant read and issuing write of 14.20 are compatible on this one table. -/
theorem healCalls (r : Rates s) (h : History ℤ (S s)) :
    Gap15.HealCalls (fields r h) (sleeper r h) where
  read _ _ _ j q k b := (follows q).heal k j b
  write _ _ j q k w := (follows q).wish k j w

end
end Gacs.Paper.Control
