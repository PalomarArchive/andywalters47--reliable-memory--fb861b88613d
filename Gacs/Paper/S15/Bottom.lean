module

public import Gacs.Paper.S15.Directed

/-! Consequences for Example 10.17 with
the homogeneous latent start of 21.4. The
remaining implication from the actual full
transition to the local write tests is explicit. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Seven (MarkedRule Paths timeMark)
variable {s : Level} {q : ℕ} {ε : ℝ} {Tr : MarkedRule q} (m : timeMark Tr)
    (p : 0 ≤ ε) (u : 4*ε ≤ 1/2) (w : Paths (q+1))
    (F : Ten.Base q → Actor s) (C : Ten.Input (Actor s) → Bool → Kind → Prop)
    {x : ℤ} {n : ℕ}

local notation "A" => groundFloor m p u w F C

/-- A homogeneous bottom symbol of latent
kind makes all initial wish checks automatic.
Directed requests are needed only on germs. -/
theorem initial_wishes {b : Strong.Word (q+1)}
    (h : ∀ i, w 0 i = b) (k : (F (b,false)).kind = .latent) (i : ℤ) :
    authored A i 0 ∧ ¬ liveAt A i 0 := by
  have f : (A).h i 0 = (b,false) := by
    simp only [groundFloor,Ten.mark,hold,Nat.floor_zero,Ten.rows,h]
  simp only [authored,liveAt,Nat.cast_zero,f,directedWishes,Kind.live]
  simp [groundFloor,k]

/-- For a clean bottom cone from the
homogeneous latent start, every terminal
live point traces to a genuine new germ at
a strictly positive date. The returned links
come from actual reads and no two successive
steps are charged to the same date. -/
theorem bottom_trace {b : Strong.Word (q+1)}
    (r : LocalWrites A) (h : ∀ i, w 0 i = b) (k : (F (b,false)).kind = .latent)
    (v : liveAt A x n) (clean : ∀ y t, cone x n y t → intact A y t) :
    ∃ t > 0, ∃ y ps, stretch A y t ps x n ∧ seed A (tick y t) := by
  have f := initial_wishes m p u w F C h k
  obtain ⟨t,_,y,ps,d,e⟩ := directed_trace A (bottom_grid m p u w F C) r v
    (Nat.zero_le _) (fun y i _ => clean y i) (fun y _ => (f y).1)
  have a : 0 ≠ t := by
    rintro rfl
    exact (f y).2 d.2.2.2.2
  exact ⟨t,Nat.pos_of_ne_zero a.symm,y,ps,d,e.resolve_left a⟩

/-- If this germ ancestry is missing,
there is a specific earlier incorrect
deterministic update of the original PCA,
with its location inside the backward cone.
No assumptions about the random field are
needed for this deterministic statement. -/
theorem bottom_cause {b : Strong.Word (q+1)}
    (r : LocalWrites A) (h : ∀ i, w 0 i = b) (k : (F (b,false)).kind = .latent)
    (v : liveAt A x n)
    (d : ¬ ∃ t > 0, ∃ y ps, stretch A y t ps x n ∧ seed A (tick y t)) :
    ∃ y j, cone x n y (j+1) ∧
      Seven.Det (w (j+1) y) ≠ Tr (Strong.localRow Strong.line w j y) := by
  have g : ¬∀ y t, cone x n y t → intact A y t :=
    fun c => d (bottom_trace m p u w F C r h k v c)
  push Not at g
  obtain ⟨y,t,l,z⟩ := g
  have bad : Ten.rows Tr w t y ∈ (Ten.base q).bad := not_not.mp fun e => z ((intact_date m p u w F C y t).mpr e)
  cases t with
  | zero => exact False.elim (Bool.false_ne_true bad)
  | succ j => exact ⟨y,j,l,(Ten.row_bad Tr w j y).mp bad⟩

end
end Gacs.Paper.Fifteen
