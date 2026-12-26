module

public import Gacs.Paper.Control.Receiver

/-! §§15.16, 16.3 and 17.2 need the parent of the newly installed letter. Recover it from the actual direction test, neighboring address and overwritten cell. No age or compatibility is inferred from the new kind alone. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s} {e : Edit s}

/-- A successful Member bid itself proves the observed 14.6 permission. -/
theorem grant {j : Bool} (q : Seventeen.offer (read i) j) : permit (front i) j :=
  ⟨q.1.2.2.2.2.2.2.1,(i.side j).2.member_requested _ q.2.1⟩

/-- Both the active and the passive sides of a qualified Member satisfy the projected caller. -/
theorem member_origin {j : Bool} (l : i.center.2.kind = .latent)
    (q : Seventeen.offer (read i) j) (a : i.adjacent j) :
    explains (front i) (installed i j q).core.val (nongerm (front i)) j := by
  have y : (front i).center.kind = .latent := l
  have h : ((front i).side j).kind = .member := q.1.1
  have z : nonGermLess (front i) j := q.2.2.1
  refine ⟨⟨z.arm,q.2.1,.inl ⟨rfl,h,q.1.2.2.1⟩⟩,(animate_iff _ _).mpr ⟨grant q,y,a⟩,
    ?_,?_,rfl⟩
  · change ((front i).side j).addr.val = slot i j + sign j
    exact (sub_add_cancel _ _).symm
  change Fourteen.compatible ((front i).side j).toCell j Kind.member
  simp [Fourteen.compatible,h,Kind.live]

/-- The only two germ origins in a legal switch are the fresh start at the center and
an expansion with the actual old 14.16 order and address. -/
theorem Wake.germ_read (w : Wake i e) (l : i.center.2.kind = .latent) (c : e.kind = .germ) :
    e.core.val.toHead = Twelve.germ (cells i).center.toHead ∨
      expands (front i) e.core.val := by
  cases w with
  | start => exact .inl rfl
  | hold => exact False.elim (Kind.noConfusion (l.symm.trans c))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from c))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from c))
  | expand j k x b v a _ _ =>
    change k = .germ at c
    rcases v with ⟨_,m,y,t⟩|⟨g,f,_⟩
    · subst k
      refine .inr ⟨j,x,⟨⟨rfl,l,y⟩,(animate_iff _ _).mpr ⟨t.1,l,a⟩⟩,m,?_,rfl⟩
      rw [b]
      exact (sub_add_cancel _ _).symm
    cases g <;> exact False.elim (Kind.noConfusion (f.symm.trans c))

/-- An installation other than a germ is explained by exactly a Member or paid extension order. -/
theorem Wake.nongerm_read (w : Wake i e) (l : i.center.2.kind = .latent)
    (c : e.kind.live) (m : e.kind ≠ .germ) :
    doesAdapt nongerm (front i) e.core.val armLess := by
  cases w with
  | start => exact False.elim (m rfl)
  | hold => exact False.elim (c.2 l)
  | gone => exact False.elim (c.1 rfl)
  | member j q a _ =>
    obtain ⟨b,y,t,f,r⟩ := member_origin l q a
    exact ⟨j,_,_,b,b.1,y,t,f,r⟩
  | expand j k x b v a _ f =>
    rcases v with ⟨z,_⟩|⟨g,z,t⟩
    · exact False.elim (m z)
    have order : nongerm (front i) j k :=
      ⟨t.1.2.2.1,t.1.2.2.2.1.trans z.symm,.inr ⟨g,z,authorized i j g t l⟩⟩
    refine ⟨j,k,x,order,order.1,(animate_iff _ _).mpr ⟨t.1.2.2.2.2.1,l,a⟩,?_,f,rfl⟩
    rw [b]
    exact (sub_add_cancel _ _).symm

/-- An actual dormant germ activation satisfies the two alternatives in the germ table. -/
theorem Follows.germ (a : Follows i d) (l : i.center.2.kind = .latent)
    (c : d.kind = .germ) :
    d.repair.toHead = Twelve.germ (cells i).center.toHead ∨ expands (front i) d.repair.toCell := by
  have e := a.activation (by simp [l,Kind.live]) (by simp [c])
  rw [e]
  exact (change_latent i a.clean l).germ_read l (a.kind.symm.trans c)

/-- Every newly activated nongerm implements a physical 14.6 animation. -/
theorem Follows.nongerm (a : Follows i d) (l : i.center.2.kind = .latent)
    (c : d.kind.live) (m : d.kind ≠ .germ) :
    doesAdapt Control.nongerm (front i) d.repair.toCell armLess := by
  rw [a.activation (by simp [l,Kind.live]) c.1]
  rw [a.kind] at c m
  exact (change_latent i a.clean l).nongerm_read l c m

end
end Gacs.Paper.Control
