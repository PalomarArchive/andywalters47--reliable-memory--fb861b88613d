module

public import Gacs.Paper.S17.Offer

/-! Lemma 17.2(4–5) for §20. An exposed member under the
actual 14.20 depth, safety and age guards can win on either
side of a weak occupant. The copied child has the prescribed
address and is a sibling at its observation date. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Repair s)) (j : Bool)

/-- An exposed, eligible donor writes the Member wish in the
direction of its absent sibling. -/
theorem shown_offer (old : Bool → Kind) (f : canGive u.center j)
    (l : ¬paired (repairCells u) (!j)) : announce u old (!j) = .member := by
  have e : exposed (repairCells u) (!j) :=
    ⟨by change u.center.kind.live; simp [f.1,Kind.live],l,f.2.1⟩
  exact ite_eq_left (show memberWish u (!j) from ⟨e,by rwa [Bool.not_not]⟩)

/-- A nonmember has strictly smaller strength than Member. -/
theorem below_member {q : Kind} (h : q ≠ .member) : q.strength < Kind.member.strength := by
  cases q with
  | channel b | growth b => cases b <;> decide
  | member => contradiction
  | _ => decide

/-- The actual strength, depth and dying comparison, including
the printed tie in favour of the donor on the right. -/
theorem wins_front (e : canGive (u.side j) j) (k : (u.side j).wish (!j) = .member)
    (p : u.center.kind ≠ .member)
    (q : (u.side (!j)).kind = .vac ∨ j = true ∨ (u.side (!j)).wish j ≠ .member)
    (free : ¬barred u j) : offer u j := by
  refine ⟨e,k,⟨?_,e.2.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2.2,?_⟩,free⟩
  · change stronger j ((u.side j).wish (!j)) u.center.kind
    rw [k]
    exact Or.inl (below_member p)
  rcases q with f|f|f
  · exact Or.inl f
  · right
    change stronger j ((u.side j).wish (!j)) ((u.side (!j)).wish (!(!j)))
    rw [k,Bool.not_not]
    by_cases z : (u.side (!j)).wish j = .member
    · exact Or.inr ⟨z.symm,f⟩
    exact Or.inl (below_member z)
  right
  change stronger j ((u.side j).wish (!j)) ((u.side (!j)).wish (!(!j)))
  rw [k,Bool.not_not]
  exact Or.inl (below_member f)

/-- A member that can give does not bar an offer from the other side. -/
theorem giver_free (e : canGive (u.side j) j) : ¬barred u (!j) := by
  rintro ⟨-,-,-,-,doom,late,-⟩
  rw [Bool.not_not] at doom late
  have room := (stages s).1
  have big : s.stop+4*s.Q = s.U := rfl
  exact e.2.2.2.2.2.1 ⟨doom,by omega⟩

/-- A tie taken by the other qualified member still yields a
successful offer. No left preference has been assumed. -/
theorem at_least_one (e : canGive (u.side j) j) (k : (u.side j).wish (!j) = .member)
    (p : u.center.kind ≠ .member)
    (valid : (u.side (!j)).kind ≠ .vac → (u.side (!j)).wish j = .member →
      canGive (u.side (!j)) (!j)) (free : ¬barred u j) : ∃ d, offer u d := by
  by_cases q : (u.side (!j)).kind = .vac ∨ j = true ∨ (u.side (!j)).wish j ≠ .member
  · exact ⟨j,wins_front u j e k p q free⟩
  push Not at q
  exact ⟨!j,wins_front u (!j) (valid q.1 q.2.2) (by rw [Bool.not_not]; exact q.2.2) p
    (Or.inr (Or.inl (by simp [q.2.1]))) (giver_free u j e)⟩

/-- A member ready to give must have a legal internal address
available. This also covers the inward central exception. -/
theorem next_address (p : valid (u.side j).toCell) (h : canGive (u.side j) j) :
    ∃ i : Address s, innerAddr s i.val ∧ (u.side j).addr.val = i.val + sign j := by
  have m := h.1
  have b : innerAddr s (u.side j).addr.val := by simpa [Twelve.legal,m] using p.1
  have t : ¬endCell (!j) (u.side j).toHead := fun e => h.2.1 (Or.inl ⟨m,e⟩)
  unfold endCell index at t
  rw [Int.emod_eq_of_lt b.1 b.2] at t
  have d : innerAddr s ((u.side j).addr.val-sign j) := by
    cases j <;> simp [innerAddr,endAddr,sign] at b t ⊢ <;> omega
  refine ⟨⟨(u.side j).addr.val-sign j,?_⟩,d,by simp⟩
  unfold innerAddr at d
  rw [Set.mem_Ico]
  omega

def calledMember (w : Counter p₁) (d : Bool) (m : Kind) := m = .member ∧ reviver u d w = .animate

/-- Every animation under the corrected rule has a unique
non-dying actual parent. The same address, color, age and
sibling tests hold on the chosen read, in both directions. -/
theorem can_restore (w : Counter p₁) (v : valid (u.side j).toCell)
    (h : reviver u j w = .animate) :
    ∃ i : Address s, let z := animate (acting u).center.toCell (u.side j).toCell .member i
    valid z ∧ Fourteen.parent (acting u) z (calledMember u w) j ∧
    siblings z (u.side j).toCell j ∧ z.age = (u.side j).age ∧
    z.color = (u.side j).color ∧ (u.side j).addr.val = z.addr.val+sign j := by
  have p := ((reviver_iff u j w).mp h).1
  obtain ⟨i,m,k⟩ := next_address u j v p.1
  have g : Fourteen.compatible (u.side j).toCell j .member := by
    simp [Fourteen.compatible,p.1.1,Kind.live]
  have a := (reviver_data _ _ _ h).2.2.2.2.2.2.2.2
  obtain ⟨e,f,l⟩ := animation (acting u).center.toCell _ _ k g
  refine ⟨i,animate_valid (acting u).center.toCell _ v m,?_,e,f,l,k⟩
  apply sole_parent
  · exact ⟨⟨rfl,h⟩,a,k,g,rfl⟩
  intro q
  have x := ((reviver_iff u (!j) w).mp q.1.2).1
  apply one_offer u
  cases j
  · exact ⟨p,x⟩
  exact ⟨x,p⟩

end
end Gacs.Paper.Seventeen
