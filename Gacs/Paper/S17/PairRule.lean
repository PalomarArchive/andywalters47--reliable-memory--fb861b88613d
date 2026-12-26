module

public import Gacs.Paper.S17.Opposition

/-! Lemma 17.2 and 14.19. The actual finite Heal-sync guard
gives both the old-link test and the sign information used by
the asynchronous argument, including modular boundary cases. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y : Marked s} {j : Bool} {a b : ℤ}

def down (x : Marked s) := x.frozen.val ≠ 0 ∧ x.raise = false

/-- Nonzero directed requests stay on the chosen sign field. -/
theorem has_sign {z : Pin} {i : Bool} (q : points z i) : z.val ≠ 0 := by
  cases i <;> simp [points] at q <;> omega

/-- On an old good edge the finite correction checks both signs
and leaves a legal edge against the old neighbour. -/
theorem single_sync (u : Input (Marked s)) (m : Bool → Depth)
    (e : u.center = x) (f : u.side j = y)
    (g : Matched x.toCell y.toCell j) (p : represents x.toCell a)
    (q : represents y.toCell b) (l : linked (height x.toCell a) (height y.toCell b))
    (r : moves u m) :
    linked (height x.toCell (a+sign x.raise)) (height y.toCell b) ∧
    (x.raise = true → ¬down x ∧ ¬down y) ∧
    (x.raise = false → down x ∧ down y) := by
  have z : |potential x.raise y.toCell b - potential x.raise x.toCell a| ≤ 1 := by
    unfold linked at l
    unfold potential signed
    rw [abs_le]
    split <;> omega
  have c := measured g p q x.raise z
  have a₀ := checks r j (by rw [e,f,c]; exact z)
  rw [e,f,c] at a₀
  obtain ⟨⟨t,d⟩,k⟩ := a₀
  obtain ⟨_,h,_⟩ := r
  rw [e] at h
  have n := has_sign h
  refine ⟨?_,?_,?_⟩
  · unfold potential signed height at k
    unfold linked height
    cases w : x.raise <;> simp [w,sign] at k ⊢ <;> omega
  · intro f
    simp [down,d,f]
  intro u
  exact ⟨⟨n,u⟩,⟨t,d.trans u⟩⟩

/-- If a regular forward age step passed the actual sibling guard,
an old link remains a unit step in height against the old neighbour.
The same calculation applies to Finish when it retains the member. -/
theorem single_forward {z : Cell s} (g : Matched x.toCell y.toCell j)
    (p : represents x.toCell a) (q : represents y.toCell b)
    (l : linked (height x.toCell a) (height y.toCell b))
    (a₀ : z.addr = x.addr) (m : z.kind = .member) (c : z.color = x.color)
    (h : represents z (a+1))
    (k : siblings x.toCell y.toCell j → siblings z y.toCell j) :
    linked (height x.toCell (a+1)) (height y.toCell b) := by
  have e := k (adjacent g p q l)
  have d : Matched z y.toCell j :=
    ⟨⟨m,by rw [a₀]; exact g.this.2⟩,g.that,by rw [a₀]; exact g.next,c.trans g.fit⟩
  have t := neighbours g
  have u : 10 < s.U := by have := stages s; unfold Level.U; omega
  unfold linked height at l
  have w := joined_height d h q (by omega) (by omega) e
  unfold linked height centerDist at w ⊢
  rw [a₀] at w
  exact w

/-- A real untampered March write is exactly such a checked
forward step, including its unit lift. -/
theorem single_march (u : Input (Cell s)) (w : Counter p₁)
    (e : u.center = x.toCell) (f : u.side j = y.toCell) (a₀ : u.adjacent j)
    (g : Matched x.toCell y.toCell j) (p : represents x.toCell a) (q : represents y.toCell b)
    (l : linked (height x.toCell a) (height y.toCell b))
    (m : (march u w).1 ≠ u.center) : linked (height x.toCell (a+1)) (height y.toCell b) := by
  have d := ((Thirteen.moves _ _).mp m).2
  have b₀ := d.2.1
  rw [e] at b₀
  apply single_forward (z := plus x.toCell) g p q l rfl g.this.1 rfl
  · unfold represents at p ⊢
    rw [(plus_age b₀).1,Int.cast_add,Nat.cast_add,p,Int.cast_one,Nat.cast_one]
  intro k
  have c := d.2.2 j a₀ (by rw [e,f]; exact k)
  rw [e,f] at c
  exact c.resolve_right fun permit => permit.2.2.1 g.that.1

end
end Gacs.Paper.Seventeen
