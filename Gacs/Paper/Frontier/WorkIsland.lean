module

public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.S20.Vote

/-! G → F. Separate the five actual work-strip and Finish tests
on tasks with and without lower damage in the direct guard. This
makes no claim of cleanliness on the wider Retrieve rectangle. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

/-- All actual hits in the direct test, if any, belong to
one removed island. The full island may extend beyond the test. -/
private theorem contained {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x y : ℤ} {a t : Time}
    (g : guarded r h x a false) (b : hitAt s L h x a false y t) :
    ∃ W, Ten.Island (Eleven.size s.plan.large s.n) (Eleven.size s.plan.large (s.n+1))
      (Ten.damage L.L.bad h) W ∧ ∀ z u, hitAt s L h x a false z u → Ten.point z u ∈ W := by
  let U := Eleven.size s.plan.large (s.n+1)
  let V := Eleven.size s.plan.large s.n
  let D := Ten.damage L.L.bad h
  have m : ¬marked s L h y t := fun k =>
    g t b.2.1 ⟨y,b.1,(marked_iff r h y t).mpr k⟩
  have miss : ¬∀ W, Ten.Island V U D W → Ten.point y t ∉ W :=
    fun k => m (Ten.lift_boot ⟨(Ten.damage_iff ..).mpr b.2.2,k⟩)
  push Not at miss
  obtain ⟨W,p,k⟩ := miss
  refine ⟨W,p,?_⟩
  intro z u c
  have d : |y-z| < Ten.grip (s.next.B:ℤ) := by
    unfold Ten.grip
    have i := Ten.in_I.mp b.1
    have j' := Ten.in_I.mp c.1
    simp only [Bool.false_eq_true,ite_false] at i j'
    rw [abs_lt]
    omega
  have l : Ten.link U (Ten.point y t) (Ten.point z u) := by
    change Restore.near (Ten.grip (s.next.B:ℤ)) y z ∧
      Ten.within (5*(upper s.plan.R (s.n+1):ℝ)) (-(t:ℝ)) (-(u:ℝ))
    refine ⟨by rw [abs_lt] at d; unfold Restore.near; omega,?_⟩
    obtain ⟨v₀,v₁⟩ := b.2.1
    obtain ⟨w₀,w₁⟩ := c.2.1
    rw [← NNReal.coe_lt_coe] at v₀ w₀
    rw [← NNReal.coe_le_coe] at v₁ w₁
    simp only [Level.high,Level.next] at v₀ w₀ v₁ w₁
    push_cast at v₀ w₀ v₁ w₁
    constructor <;> linarith! only [v₀,v₁,w₀,w₁]
  exact (Ten.far_iff _ _ _).mp p.2.2 _ k _ ((Ten.damage_iff ..).mpr c.2.2) l

namespace Stage.Task
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Task)

def clearWork := ∀ t, ¬smudge j.s j.L j.h e.x e.a t

def oneIsland :=
  (∃ t, smudge j.s j.L j.h e.x e.a t) ∧
    ∃ W, Ten.Island (Eleven.size j.s.plan.large j.s.n) (Eleven.size j.s.plan.large (j.s.n+1))
      (Ten.damage j.L.L.bad j.h) W ∧
      ∀ z u, hitAt j.s j.L j.h e.x e.a false z u → Ten.point z u ∈ W

theorem splitWork : e.clearWork ∨ e.oneIsland := by
  by_cases h : ∃ t, smudge j.s j.L j.h e.x e.a t
  · refine Or.inr ⟨h,?_⟩
    obtain ⟨t,y,q⟩ := h
    exact contained _ _ e.openAt q
  exact Or.inl fun t a => h ⟨t,a⟩

theorem covered {P : Prop} (a : e.clearWork → P) (b : e.oneIsland → P) : P :=
  (splitWork e).elim a b

end Stage.Task
end
end Gacs.Paper.Frontier
