module

public import Gacs.Paper.S14.Animate

/-! D14.5. Parent is the animation parent. The
comparison is in each candidate's colony, as defined
by D12.3. A prior creation of a latent letter has
no part in this test. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (a : Cell s)
    (caller : Bool → Kind → Prop) (j : Bool)

def explains :=
  caller j a.kind ∧ adapt u j = .animate ∧
  (u.side j).addr.val = a.addr.val + sign j ∧
  compatible (u.side j).toCell j a.kind ∧
  a = animate u.center.toCell (u.side j).toCell a.kind a.addr

def distance (x : Cell s) := |index x.toHead-center s|
def nearer :=
  if index a.toHead = center s then j = false else
    distance (u.side j).toCell < distance (u.side (!j)).toCell

def parent := explains u a caller j ∧ (explains u a caller (!j) → nearer u a j)

/-- A possible animation explanation yields the
link at the actual view, a live non-dying parent and
the correct outgoing flag. -/
theorem explained (e : explains u a caller j) :
    siblings a (u.side j).toCell j ∧ a.age = (u.side j).age ∧
    a.color = (u.side j).color ∧ (u.side j).dying.self = false ∧
    issue u j ∧ u.adjacent j ∧ u.center.kind = .latent := by
  obtain ⟨_,f,k,h,z⟩ := e
  obtain ⟨l,c,b⟩ := animation u.center.toCell _ _ k h
  rw [← z] at l c b
  obtain ⟨⟨p,q⟩,r,t⟩ := (animate_iff u j).mp f
  exact ⟨l,c,b,p,q,t,r⟩

/-- When just one side explains this exact outcome,
that side is the parent even if the other side is
nearer to the center. -/
theorem sole_parent (e : explains u a caller j) (d : ¬explains u a caller (!j)) :
    parent u a caller j := ⟨e,fun b => False.elim (d b)⟩

/-- There cannot be two different directions
satisfying the definition of parent. -/
theorem parent_unique : ¬(parent u a caller false ∧ parent u a caller true) := by
  rintro ⟨⟨e,p⟩,⟨f,q⟩⟩
  have l := p f
  have r := q e
  by_cases h : index a.toHead = center s
  · simp [nearer,h] at r
  · simp [nearer,h] at l r; exact lt_asymm l r

/-- At the center the left candidate is the parent
when both explanations are available. -/
theorem center_parent (e : explains u a caller false)
    (h : index a.toHead = center s) :
    parent u a caller false := ⟨e,fun _ => by simp [nearer,h]⟩

/-- For sites strictly inside the two ends, the
nearer parent is the right one strictly left of center,
and the left one otherwise, including the center. -/
theorem inner_choice (l : explains u a caller false) (r : explains u a caller true)
    (m : 0 < index a.toHead) (n : index a.toHead < (s.Q:ℤ)-1) :
    parent u a caller (decide (index a.toHead < center s)) := by
  have x := linked_mod (explained _ _ _ _ l).1
  have y := linked_mod (explained _ _ _ _ r).1
  simp only [sign,Bool.false_eq_true,ite_false,ite_true] at x y
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at x y
  by_cases h : index a.toHead < center s
  · rw [decide_eq_true h]
    refine ⟨r,fun _ => ?_⟩
    simp only [nearer,ite_eq_right h.ne,distance,Bool.not_true,x,y]
    rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
  · rw [decide_eq_false h]
    rcases (le_of_not_gt h).eq_or_lt with g|g
    · exact center_parent _ _ _ l g.symm
    refine ⟨l,fun _ => ?_⟩
    simp only [nearer,ite_eq_right g.ne',distance,Bool.not_false,x,y]
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega

end
end Gacs.Paper.Fourteen
