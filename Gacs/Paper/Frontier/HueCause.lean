module

public import Gacs.Paper.Frontier.HueKeep

/-! §§14.16, 21.12. What can clear a cell on the installed rule. A dormant cell leaves its place only when it was retired,
a settled sender stands across a gap, and across a gap there is a member offer, an arm request, or a germ order of its own color
while neither of its sides is marked. -/

@[expose] public section

namespace Gacs.Paper.Control
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i : Input (S s)} {d : D s}

/-- Something across a gap on side j that may send the cell away. -/
def sendsAway (i : Input (S s)) (j : Bool) : Prop :=
  i.adjacent j = false ∧ (Seventeen.offer (read i) j ∨ (∃ g, extRequest i j g) ∨ (gOrder i j ∧ ∀ r, ¬hueMark i r))

theorem stays_near (lat : i.center.2.kind = .latent) (none : ∀ j, ¬sendsAway i j) : (prefer i).kind ≠ .vac := by
  have old : i.center.2.kind ≠ .vac := by rw [lat]; decide
  have start : (germStart i).kind ≠ .vac := by change Kind.germ ≠ .vac; decide
  have side (j : Bool) : i.adjacent j = true ∨ i.adjacent j = false := by cases i.adjacent j <;> simp
  have member (j : Bool) (q : Seventeen.offer (read i) j) : i.adjacent j = true :=
    (side j).resolve_right fun a => none j ⟨a,.inl q⟩
  have arm (j g : Bool) (q : extRequest i j g) : i.adjacent j = true :=
    (side j).resolve_right fun a => none j ⟨a,.inr (.inl ⟨g,q⟩)⟩
  have order (j : Bool) (q : gOrder i j) : i.adjacent j = true := by
    rcases q.2.2.2.2 with a|a
    · exact a
    exact (side j).resolve_right fun b => none j ⟨b,.inr (.inr ⟨q,a⟩)⟩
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
    · rename_i h; exact receive_near (order _ h.1) (by decide) start
    split
    · rename_i h; exact receive_near (order _ h) (by decide) start
    split
    · exact old
    exact start
  unfold prefer
  split
  · exact take _ _
  split
  · exact take _ _
  exact yield_near old (arm _) (yield_near old (arm _) plain)

/-- The causes of a clearing, all on one read. -/
theorem vacated (lat : i.center.2.kind = .latent) (gone : (change i).kind = .vac) :
    i.center.2.death.dying = true ∧ clears i ∧ ∃ j, sendsAway i j := by
  have old : i.center.2.kind ≠ .vac := by rw [lat]; decide
  unfold change at gone
  rw [ite_eq_right old,ite_eq_left lat] at gone
  have away : (prefer i).kind = .vac := by
    by_contra no
    unfold dormant at gone
    rw [ite_eq_right no] at gone
    exact no gone
  have cause : ∃ j, sendsAway i j := by
    by_contra no
    push Not at no
    exact stays_near lat no away
  unfold dormant at gone
  rw [ite_eq_left away] at gone
  split at gone
  · exact False.elim (Kind.noConfusion (show Kind.germ = .vac from gone))
  rename_i flag
  split at gone
  · rename_i ok
    exact ⟨by simpa using flag,ok,cause⟩
  split at gone
  · exact False.elim (Kind.noConfusion (show Kind.germ = .vac from gone))
  exact (old gone).elim

theorem Follows.vacated (a : Follows i d) (lat : i.center.2.kind = .latent) (gone : d.kind = .vac) :
    i.center.2.death.dying = true ∧ clears i ∧ ∃ j, sendsAway i j :=
  Control.vacated lat (a.kind ▸ gone)

#print axioms Follows.vacated
end
end Gacs.Paper.Control
