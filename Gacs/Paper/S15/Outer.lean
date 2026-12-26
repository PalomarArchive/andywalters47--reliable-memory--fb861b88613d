module

public import Gacs.Paper.S15.BaseRow

/-! Use hypothesis (d) of 15.12 directly
when y₀ is a left outer cell. Keep the
scope of that term explicit for germs. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q i : Event} {ps : List Event}
    {y : Event} {n : ℕ}

/-- Belonging to the same colony bounds
the displacement by QB, with no assumption
on kinds, ages or equality of raw origins. -/
theorem in_one_colony (r : colonyAt A y = colonyAt A q) :
    q.x-y.x < (s.Q:ℤ)*s.B := by
  obtain ⟨⟨m,_⟩,b⟩ := located y.x (atCell A y).toHead
  obtain ⟨⟨_,k⟩,v⟩ := located q.x (atCell A q).toHead
  have h : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have d := mul_lt_mul_of_pos_right k h
  have l := mul_nonneg m h.le
  unfold colonyAt at r
  omega

/-- If all negative addresses count as
left outer cells under (d), the required
one-sided displacement follows on the
uncut path, including for germs. -/
theorem right_reach (a : rawTo A y p n)
    (g : Grid A) (b : A.M.B = s.B) (h : Chain (withinStep A) p ps q)
    (d : addrAt A y < 0 → colonyAt A y = colonyAt A q) :
    q.x-y.x < 3*(s.Q:ℤ)*s.B := by
  rcases lt_or_ge (addrAt A y) 0 with m|m
  · have k := in_one_colony A (d m)
    rw [mul_assoc]
    have z : 0 ≤ (s.Q:ℤ)*s.B := by positivity
    omega
  exact nonnegative_base A a (fun _ v => base_chain A g b h v) (last_vertex h) m

/-- An exposed negative germ is in the
late part of its work period. Its left
endpoint lies strictly above −2Q. -/
theorem exposed_negative (k : (atCell A y).kind = .germ) (l : addrAt A y < 0)
    (a : ¬ legitimate (atCell A y) false) :
    s.stop ≤ (ageAt A y).val ∧ -(2*(s.Q:ℤ)) < addrAt A y := by
  have m : outward (atCell A y) false := by
    simp [outward,center]
    unfold addrAt at l; omega
  have r : ¬((atCell A y).age.val < s.stop ∨ (atCell A y).addr.val = germEnd s false) :=
    fun e => a (Or.inr (Or.inr (Or.inr ⟨k,m,e⟩)))
  have d : -(2*(s.Q:ℤ)) ≤ addrAt A y := (atCell A y).addr.property.1
  simp only [germEnd,Bool.false_eq_true,ite_false] at r
  unfold ageAt addrAt
  unfold addrAt at d
  omega

/-- Under the narrower interpretation
of (d) only an exposed negative germ can
remain as an exception, with both exact
consequences of that exposure. -/
theorem reach_or_late (a : rawTo A y p n)
    (g : Grid A) (b : A.M.B = s.B) (h : Chain (withinStep A) p ps q)
    (vy : valid (atCell A y)) (ly : (atCell A y).kind.live)
    (e : ¬legitimate (atCell A y) false)
    (d : (atCell A y).kind.extension false → colonyAt A y = colonyAt A q) :
    q.x-y.x < 3*(s.Q:ℤ)*s.B ∨
      ((atCell A y).kind = .germ ∧ addrAt A y < 0 ∧
        s.stop ≤ (ageAt A y).val ∧ -(2*(s.Q:ℤ)) < addrAt A y) := by
  by_cases z : (atCell A y).kind = .germ ∧ addrAt A y < 0
  · exact Or.inr ⟨z.1,z.2,exposed_negative A z.1 z.2 e⟩
  exact Or.inl (right_reach A a g b h (fun m => d
    (extension_of_side vy ly (fun k => z ⟨k,m⟩) m)))

end
end Gacs.Paper.Fifteen
