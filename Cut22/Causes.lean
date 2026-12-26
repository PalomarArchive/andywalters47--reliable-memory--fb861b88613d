module

public import Gacs.Paper.Control.Living

/-! The Die timer of a member runs only while one of its two sides is open. Rival challenges address germs,
the residence limit addresses other kinds, and no extension bid outranks a member. -/

@[expose] public section

namespace Gacs.Paper.Contested
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (i : Input (Control.S s))

/-- The complete list of causes for a member. -/
theorem member_charged (m : i.center.2.kind = .member) :
    charged i ↔ purgeHere i ∨ marksKill i := by
  constructor
  · rintro (h|h|h|h|h|h|h)
    · exact (h.1 m).elim
    · obtain ⟨j,h⟩ := h
      have g : i.center.2.kind = .germ := h.1.1
      rw [m] at g
      cases g
    · exact .inl h
    · exact .inr h
    · obtain ⟨_,j,g,h⟩ := h
      have a := h.1.2.2.1.1
      have w : _root_.Gacs.Paper.Fourteen.intended (front i) j = _root_.Gacs.Paper.Fourteen.ext g (!j) := h.1.2.2.2.1
      have c : (front i).center.kind = .member := m
      rw [w,c] at a
      cases g <;> cases j <;> simp [stronger,_root_.Gacs.Paper.Fourteen.ext,Kind.strength] at a
    · obtain ⟨⟨j,h⟩,_⟩ := h
      rw [m] at h
      cases h
    · exact (h.1.2.1 m).elim
  · rintro (h|h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))

/-- A member whose timer runs has an unsupported side which is not its own end. -/
theorem charged_open (m : i.center.2.kind = .member) (h : charged i) :
    ∃ j, ¬supportsAt (cells i) j ∧ ¬endCell j (cells i).center.toHead := by
  have c : (cells i).center.kind = .member := m
  rcases (member_charged i m).mp h with ⟨j,a,b,_⟩|⟨_,j,_,a,b⟩
  · exact ⟨j,a,fun e => purge_member i m b (.inl ⟨c,e⟩)⟩
  · exact ⟨j,fun q => a q.1,fun e => b (.inl ⟨c,e⟩)⟩

/-- A quiet call resets the Die timer. -/
theorem quiet_resets (m : i.center.2.kind = .member)
    (h : ∀ j, supportsAt (cells i) j ∨ endCell j (cells i).center.toHead) :
    timerOut i = some (fresh p₁) := by
  refine ite_eq_right fun c => ?_
  obtain ⟨j,a,b⟩ := charged_open i m c
  exact (h j).elim a b

end
end Gacs.Paper.Contested
