module

public import Gacs.Paper.S15.Donor

/-! 15.3 with arbitrary offsets, local birth
tests at the vertices and donor watches. The
physical spacing of old positions is derived
from regularity, with no common grid assumed. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q u v w : Event} {ps qs : List Event}

def cleared (i j : Event) :=
  link A i j ∧ tested A i ∧ (horizontal A i j → tested A j) ∧
    (parental A i j → watches A i j)

def checked (i : Event) (l : List Event) (j : Event) :=
  Chain (cleared A) i l j ∧ (l = [] → priorSite A i.x i.t)

/-- A checked chain is a path with exactly
the listed vertices and no extra steps. -/
theorem checked_path (h : checked A p ps q) : path A p ps q :=
  weaken h.1 fun _ _ e => e.1

/-- For each original type of link the left
site provides an old position throughout the
closed interval and the right endpoint supplies
one there too. -/
theorem cleared_positions (a : Checks A) (e : cleared A p q) :
    along (oldSites A a.regular) p q ∧ priorSite A q.x q.t := by
  obtain ⟨z,m,n,d⟩ := e
  have f := displacement A _ _ z
  rcases z with h|h|h
  · constructor
    · refine ⟨f,fun t k => ?_⟩
      rcases lt_or_eq_of_le k.1 with l|l
      · exact prior_vertical A a.toGround h l k.2
      rw [← l]
      exact prior_live A a.toGround m h.2.2.1
    rw [← h.1]
    exact prior_vertical A a.toGround h h.2.1 le_rfl
  · specialize n h
    have g : p.t = q.t ∧ priorSite A p.x p.t ∧ priorSite A q.x q.t := by
      rcases h with h|h
      · exact ⟨h.1,prior_right A a.toGround m n h⟩
      exact ⟨h.1.symm,(prior_right A a.toGround n m h).symm⟩
    refine ⟨⟨f,fun i b => ?_⟩,g.2.2⟩
    rw [le_antisymm b.1 (b.2.trans g.1.ge) |>.symm]
    exact g.2.1
  exact ⟨⟨f,fun _ k => prior_parent A a m h (d h) k⟩,current_child A a.toGround h⟩

/-- The old positions of a cleared path
satisfy the physical spacing test at all
times, including a singleton's one date. -/
theorem old_path (a : Checks A) (h : checked A p ps q) :
    Chain (along (oldSites A a.regular)) p ps q ∧ priorSite A q.x q.t := by
  obtain ⟨h,b⟩ := h
  induction h with
  | nil => exact ⟨.nil _,b rfl⟩
  | step e _ ih =>
    obtain ⟨z,f⟩ := cleared_positions A a e
    obtain ⟨r,l⟩ := ih (fun _ => f)
    exact ⟨.step z r,l⟩

/-- Crossing for general, possibly misaligned
paths, with the timer, legal-birth and observation
requirements made explicit. One original vertex
lies on a closed interval of the other original
path or is its terminal point. -/
theorem lemma153_clear (a : Checks A)
    (h : checked A p ps u) (g : checked A q qs v)
    (l : p.t = q.t) (r : u.t = v.t) (m : p.x ≤ q.x) (e : v.x ≤ u.x) :
    meeting p ps q qs := by
  obtain ⟨d,i⟩ := old_path A a h
  obtain ⟨c,j⟩ := old_path A a g
  exact crossing d c i j l r m e

end
end Gacs.Paper.Fifteen
