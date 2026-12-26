module

public import Gacs.Paper.Control.Motion

/-! The same watch and offer writes supply 17.2 and the issuing side of 14.18. The raw 14.5 vacancy signal is a distinct projection. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- Every Member wish issued under the depth priority receives the associated active flag. -/
theorem Follows.advert (a : Follows i d) (j : Bool) (c : announces i j)
    (present : canGive d.repair (!j)) :
    d.repair.wish j = .member := by
  have t := c.1.1.1
  obtain ⟨x,rfl⟩ := a.on (a.remains t)
  rw [put_repair] at present ⊢
  rw [D.member_iff,D.liveBid_iff]
  refine ⟨?_,?_,present⟩
  · exact (wish_member i j).mpr c
  have u : i.center.2.kind.live := t
  have f := face_member i j c
  simp only [assembled,writeCore,u,ite_true,f]

theorem Follows.called (a : Follows i d) (p : d.kind = .member) (j : Bool)
    (w : d.repair.wish j = .member) : wishStep i j = .member := by
  obtain ⟨x,rfl⟩ := a.on (by simp [p])
  rw [put_repair] at w
  simp only [D.repair,D.actor,assembled] at w
  by_contra c
  simp [c] at w

/-- A recorded outgoing Member signal is backed by the exact old exposure and grant tests. -/
theorem Follows.wish (a : Follows i d) (p : d.kind = .member) (j : Bool)
    (w : d.repair.wish j = .member) : memberWish (read i) j := by
  obtain ⟨x,rfl⟩ := a.on (by simp [p])
  rw [put_repair] at w
  simp only [D.repair,D.actor,assembled] at w
  by_cases c : wishStep i j = Kind.member
  · exact ((wish_member i j).mp c).1
  simp [c] at w

/-- Both Watch-depth and the neighboring Dying report are simultaneous old-letter reads.
The depth is at most the plain copy through an observed rear. -/
theorem Follows.watch (a : Follows i d) (l : d.kind.live) (j : Bool) :
    (d.repair.depth j).val ≤
      (Thirteen.watch (observesRear (read i) j) (((read i).side j).depth j)).val ∧
    d.repair.dying.side j = (observeDeath (front i)).side j := by
  have old : i.center.2.kind ≠ .vac := fun h => l.2 (a.fresh h l.1).1
  obtain ⟨x,rfl⟩ := a.on l.1
  rw [put_repair]
  change (depthStep i j).val ≤ _ ∧
    (if i.center.2.kind = .vac then fun _ => false else watchStep i) j = _
  constructor
  · exact depthStep_le i j
  rw [ite_eq_right old]
  unfold watchStep observeDeath watchDying
  dsimp only
  split
  · rename_i g
    split
    · rfl
    rename_i h
    exact False.elim (h g)
  rename_i g
  split
  · rename_i h
    exact False.elim (g h)
  rfl

/-- The raw law: an observed rear which is not on its last countdown call is copied. -/
theorem Follows.spare (a : Follows i d) (j : Bool) (b : lends i j) :
    d.repair.depth j = Thirteen.watch True (((read i).side j).depth j) :=
  by
    obtain ⟨x,rfl⟩ := a.on (a.remains b.1.1.2.1)
    rw [put_repair]
    change depthStep i j = _
    rw [depthStep_lends i b,Thirteen.watch,ite_eq_left trivial]

/-- The rear observation implies that the center was live and cannot have been erased. -/
theorem Follows.rear (a : Follows i d) (j : Bool) (b : lendsDepth (read i) j) :
    d.repair.depth j = Thirteen.watch (lendsDepth (read i) j) (((read i).side j).depth j) :=
  by
    rw [a.spare j (lends_of_lendsDepth i b),Thirteen.watch,Thirteen.watch,
      ite_eq_left trivial,ite_eq_left b]

/-- Through any observed rear, the new depth is at least the smaller of the old depth
and the copy. -/
theorem Follows.sticky (a : Follows i d) (j : Bool) (b : observesRear (read i) j) :
    min ((read i).center.depth j).val
      (Thirteen.watch True (((read i).side j).depth j)).val ≤ (d.repair.depth j).val :=
  by
    obtain ⟨x,rfl⟩ := a.on (a.remains b.1.2.1)
    rw [put_repair]
    change _ ≤ (depthStep i j).val
    rw [Thirteen.watch,ite_eq_left trivial]
    exact depthStep_keep i b

/-- The stored depth is never below what a non-dying rear would have lent. -/
theorem Follows.atLeast (a : Follows i d) (_ : d.kind.live) (j : Bool) :
    (Thirteen.watch (lendsDepth (read i) j) (((read i).side j).depth j)).val ≤
      (d.repair.depth j).val := by
  by_cases b : lendsDepth (read i) j
  · rw [a.rear j b]
  rw [Thirteen.watch,ite_eq_right b]
  exact (Nat.min_le_right _ _).trans (d.repair.depth j).property.1

/-- A paired rear used for credit is the actual pitch at the nominal displacement. -/
theorem credit_side {X Y : Type} (L : Ten.Alphabet X Y) (B : ℕ) (w : Config ℤ X) (x : ℤ) (j : Bool)
    (h : (ports L (Ten.neighborhood L B w x)).adjacent j) :
    (ports L (Ten.neighborhood L B w x)).side j = w (Ten.shift x j B) := by
  let r := Ten.neighborhood L B w x
  have g : L.present r.center ∧ seenLetter L (r.side j) := by
    by_contra e
    change (ports L r).adjacent j at h
    simp [ports,e] at h
  rw [(unchanged L _ j g.1 g.2).1]
  have adj : (Ten.port L B w x j).2 = true := (unchanged L _ j g.1 g.2).2.symm.trans h
  change (Ten.port L B w x j).1 = _
  by_cases y : ∃ z, Ten.neighbor L B w x j z
  · simp only [Ten.port,dite_eq_left y,decide_eq_true_eq] at adj ⊢
    rw [adj.1]
  simp [Ten.port,y] at adj

theorem Follows.seat (a : Follows i d) (out : d.kind = .member) :
    d.residence = addSeat i := by
  obtain ⟨x,rfl⟩ := a.on (by simp [out])
  rw [put_residence]
  rw [a.kind] at out
  exact ite_eq_left out

theorem Follows.seat_floor (a : Follows i d) (j : Bool) (first : i.center.2.kind = .member)
    (out : d.kind = .member) (pr : paired (cells i) j) (rear : (i.side j).2.kind = .member)
    (aim : if j then i.center.2.core.val.addr.val < center s else center s ≤ i.center.2.core.val.addr.val) :
    min 38 (min (i.center.2.residence.val+1) (max 17 (i.side j).2.residence.val+1)) ≤ d.residence.val := by
  have dir : facing i = j := by
    unfold facing
    cases j <;> simp only [Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq,
      decide_eq_false_iff_not,not_lt] at aim ⊢ <;> exact aim
  subst j
  rw [a.seat out,addSeat,ite_eq_left (show i.center.2.kind = .member ∧
    (i.side (facing i)).2.kind = .member ∧ paired (cells i) (facing i) from ⟨first,rear,pr⟩)]

/-- The §17.2 watch and offer table holds on every physical read of the actual medium. -/
theorem writesFace (r : Rates s) : WritesFace (portal r) where
  watch _ _ _ j _ q := (follows q).rear j
  credit := by
    refine ⟨fun v => v.2.residence.val,?_,?_⟩
    · intro w x v j _ q _ _ first out pair rear aim
      have side := credit_side (medium r).L (medium r).B w x j pair.1
      rw [←side] at rear ⊢
      exact (follows q).seat_floor j first out pair rear aim
    intro w x v j _ q _ _ g y edge
    exact (follows q).advert j ⟨g,y,edge⟩

/-- The signed freeze and correction of the active step give exactly the member-update table. -/
theorem memberUpdates (r : Rates s) (h : History ℤ (S s)) :
    MemberUpdates (scene r h) (fun v => v.2.raise) where
  assign _ _ _ q k l :=
    ⟨_,_,(follows q).freeze k l,(follows q).frozen k l⟩

end
end Gacs.Paper.Control
