module

public import Gacs.Paper.Control.Output

/-! §§14.16, 21.12. The installed color marks at a border, one call at a time.
A marked dormant cell can be sent away only by a member or an arm off its own grid. -/

@[expose] public section

namespace Gacs.Paper.Control
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i w : Input (S s)} {d : D s}

theorem receive_near {j : Bool} {k : Kind} {e : Edit s} (near : i.adjacent j = true)
    (a : k ≠ .vac) (b : e.kind ≠ .vac) : (receive i j k e).kind ≠ .vac := by
  unfold receive
  rw [ite_eq_left near]
  split
  · dsimp only
    split
    · exact a
    exact b
  exact b

theorem yield_near {j : Bool} {e : Edit s} (old : i.center.2.kind ≠ .vac)
    (near : ∀ g, extRequest i j g → i.adjacent j = true) (b : e.kind ≠ .vac) :
    (growYield i j e).kind ≠ .vac := by
  unfold growYield
  split
  · rename_i h
    obtain ⟨g,r⟩ := h.2
    rw [ite_eq_left (near g r)]
    split
    · exact b
    exact old
  exact b

theorem expired_flag (h : timerOut i = none) : i.center.2.death.dying = true := by
  unfold timerOut at h
  split at h
  · unfold Fourteen.next at h
    split at h
    · rename_i k
      unfold killNow at k
      exact ((Bool.and_eq_true _ _).mp k).1
    simp at h
  simp at h

/-- One marked side is enough: no germ order across a gap is accepted. -/
theorem marked_order (mark : ∃ r, hueMark i r) {j : Bool} (o : gOrder i j) :
    i.adjacent j = true :=
  o.2.2.2.2.resolve_right fun h => mark.elim h

theorem marked_stays (lat : i.center.2.kind = .latent) (mark : ∃ r, hueMark i r)
    (member : ∀ j, Seventeen.offer (read i) j → i.adjacent j = true)
    (arm : ∀ j g, extRequest i j g → i.adjacent j = true) : (change i).kind ≠ .vac := by
  have old : i.center.2.kind ≠ .vac := by rw [lat]; decide
  have start : (germStart i).kind ≠ .vac := by change Kind.germ ≠ .vac; decide
  have take (j : Bool) (q : Seventeen.offer (read i) j) : (takeMember i j q).kind ≠ .vac := by
    unfold takeMember
    rw [ite_eq_left (member j q)]
    split
    · exact start
    split
    · change Kind.member ≠ .vac; decide
    exact old
  have plain : (plainOther i).kind ≠ .vac := by
    unfold plainOther
    split
    · rename_i h; exact receive_near (arm _ _ h.1) (by decide) start
    split
    · rename_i h; exact receive_near (arm _ _ h.1) (by decide) start
    split
    · rename_i h; exact receive_near (arm _ _ h.1) (by decide) start
    split
    · rename_i h; exact receive_near (arm _ _ h.1) (by decide) start
    split
    · rename_i h; exact receive_near (marked_order mark h.1) (by decide) start
    split
    · rename_i h; exact receive_near (marked_order mark h) (by decide) start
    split
    · exact old
    exact start
  have best : (prefer i).kind ≠ .vac := by
    unfold prefer
    split
    · exact take _ _
    split
    · exact take _ _
    exact yield_near old (arm _) (yield_near old (arm _) plain)
  unfold change
  rw [ite_eq_right old,ite_eq_left lat]
  unfold dormant
  rw [ite_eq_right best]
  exact best

/-- The same for the letter actually written. -/
theorem Follows.marked_stays (a : Follows i d) (lat : i.center.2.kind = .latent)
    (mark : ∃ r, hueMark i r)
    (member : ∀ j, Seventeen.offer (read i) j → i.adjacent j = true)
    (arm : ∀ j g, extRequest i j g → i.adjacent j = true) : d.kind ≠ .vac := by
  rw [a.kind]
  exact Control.marked_stays lat mark member arm

/-- A mark lasts to the next read `w` of the same cell, unless that read shows a germ
of the cell's own color on the marked side. -/
theorem Follows.mark_lasts (a : Follows i d) (old : i.center.2.kind ≠ .vac)
    (on : d.kind = .germ ∨ d.kind = .latent) (same : w.center.2 = d) (trust : recalls w)
    {r : Bool} (mark : hueMark i r) (side : (w.side r).2.kind = .germ → ¬alike w r) :
    hueMark w r := by
  by_cases g : (w.side r).2.kind = .germ
  · exact .inl ⟨g,side g⟩
  refine .inr ⟨g,trust,?_⟩
  rw [same]
  exact (held_marks i d (marks_write a old on) r).mpr mark

/-- A retiring germ is flagged, so its marks stay trusted. -/
theorem retired_flag (g : i.center.2.kind = .germ) (l : (change i).kind = .latent) :
    (change i).death.dying = true := by
  have nv : i.center.2.kind ≠ .vac := by rw [g]; decide
  have nl : i.center.2.kind ≠ .latent := by rw [g]; decide
  have eq : change i = living i := by unfold change; rw [ite_eq_right nv,ite_eq_right nl]
  rw [eq] at l ⊢
  unfold living at l ⊢
  split at l
  · rename_i none
    exact expired_flag none
  rename_i t _
  split at l
  · unfold finish at l ⊢
    split at l
    · rename_i cut term
      rw [ite_eq_left cut,ite_eq_left term]
      rfl
    exact False.elim (Kind.noConfusion (show Kind.member = .latent from l))
  exact False.elim (nl l)

/-- An unlike germ in sight marks its side in the same call. -/
theorem seen_marks {r : Bool} (g : (i.side r).2.kind = .germ) (no : ¬alike i r) : hueMark i r :=
  .inl ⟨g,no⟩

#print axioms Follows.marked_stays
#print axioms Follows.mark_lasts
#print axioms retired_flag
end
end Gacs.Paper.Control
