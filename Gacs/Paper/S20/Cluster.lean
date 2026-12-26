module

public import Gacs.Paper.S20.Before

/-! Consumer F, 20.2 part 2 and 20.7.
Under the clean upper guard, actual
lower faults in the direct work area
belong to at most one island. In the
wider retrieval window use the explicit
five-width distance condition. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x y z : ℤ} {a t u : Time} {j : Bool}

def hitAt (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (a : Time)
    (j : Bool) (y : ℤ) (t : Time) :=
  y ∈ Ten.I s.next.B x j ∧ Ten.active s.next.high a t ∧ h y t ∈ L.L.bad

def smudge (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (a t : Time) :=
  ∃ y, hitAt s L h x a false y t

def narrow (s : Level) (t u : Time) := |(t:ℝ)-u| < 15*(s.high:ℝ)

/-- The five-period time window is
open on one side. Any two lower hits
inside it and less than 4.4 upper body
lengths apart are members of one removed
island, so their separation is small. -/
theorem grouped_grip (g : guarded r h x a j)
    (b : hitAt s L h x a j y t) (c : hitAt s L h x a j z u)
    (d : 10*|y-z| < 44*(s.next.B:ℤ)) :
    |y-z| < 11*(s.B:ℤ)+2*((s.B:ℤ)/10)-(s.B:ℤ)/2 ∧ narrow s t u := by
  let U := Eleven.size s.plan.large (s.n+1)
  let V := Eleven.size s.plan.large s.n
  let D := Ten.damage L.L.bad h
  have m : ¬marked s L h y t := fun k =>
    g t b.2.1 ⟨y,b.1,(marked_iff r h y t).mpr k⟩
  have miss : ¬∀ W, Ten.Island V U D W → Ten.point y t ∉ W :=
    fun k => m (Ten.lift_boot ⟨(Ten.damage_iff ..).mpr b.2.2,k⟩)
  push Not at miss
  obtain ⟨W,p,k⟩ := miss
  have l : Ten.link U (Ten.point y t) (Ten.point z u) := by
    change Restore.near (Ten.grip (s.next.B:ℤ)) y z ∧
      Ten.within (5*(upper s.plan.R (s.n+1):ℝ)) (-(t:ℝ)) (-(u:ℝ))
    refine ⟨by have := abs_lt.mp (show |y-z| < Ten.grip (s.next.B:ℤ) by unfold Ten.grip; omega); unfold Restore.near; omega,?_⟩
    obtain ⟨v₀,v₁⟩ := b.2.1
    obtain ⟨w₀,w₁⟩ := c.2.1
    rw [← NNReal.coe_lt_coe] at v₀ w₀
    rw [← NNReal.coe_le_coe] at v₁ w₁
    simp only [Level.high,Level.next] at v₀ w₀ v₁ w₁
    push_cast at v₀ w₀ v₁ w₁
    constructor <;> linarith! only [v₀,v₁,w₀,w₁]
  have e := (Ten.far_iff _ _ _).mp p.2.2 _ k _ ((Ten.damage_iff ..).mpr c.2.2) l
  have width := p.2.1.2 _ k _ e
  change y-z < 9*(s.B:ℤ)+2*((s.B:ℤ)/2)-(s.B:ℤ)/2 ∧ z-y < 9*(s.B:ℤ)+2*((s.B:ℤ)/2)-(s.B:ℤ)/2 at width
  have q := (Ten.close_bounds (Ten.island_close p k e)).2
  change -(t:ℝ) - -(u:ℝ) < 15*(upper s.plan.R s.n:ℝ) ∧
    -(u:ℝ) - -(t:ℝ) < 15*(upper s.plan.R s.n:ℝ) at q
  rw [abs_lt,narrow,abs_lt,Level.high]
  push_cast
  exact ⟨by omega,by constructor <;> linarith⟩

theorem grouped_shift (g : guarded r h x a j)
    (b : hitAt s L h x a j y t) (c : hitAt s L h x a j z u)
    (d : |y-z| < 4*(s.next.B:ℤ)) :
    |y-z| < 11*(s.B:ℤ)+2*((s.B:ℤ)/10)-(s.B:ℤ)/2 ∧ narrow s t u :=
  grouped_grip r h g b c (by omega)

theorem grouped_twelve (g : guarded r h x a j)
    (b : hitAt s L h x a j y t) (c : hitAt s L h x a j z u)
    (d : |y-z| < 4*(s.next.B:ℤ)) :
    |y-z| < 12*(s.B:ℤ) ∧ narrow s t u := by
  obtain ⟨w,n⟩ := grouped_shift r h g b c d
  exact ⟨by omega,n⟩

/-- Keep the earlier estimate available at existing callers. -/
theorem grouped (g : guarded r h x a j)
    (b : hitAt s L h x a j y t) (c : hitAt s L h x a j z u)
    (d : |y-z| < 4*(s.next.B:ℤ)) :
    |y-z| < 12*(s.B:ℤ) ∧ narrow s t u := by
  obtain ⟨w,n⟩ := grouped_twelve r h g b c d
  exact ⟨by omega,n⟩

/-- No two direct lower hits differ
by as much as fifteen lower periods.
This is the exceptional duration used in
the three executions of Compute. -/
theorem brief (g : guarded r h x a false)
    (b : smudge s L h x a t) (c : smudge s L h x a u) : narrow s t u := by
  obtain ⟨y,p⟩ := b
  obtain ⟨z,k⟩ := c
  apply (grouped r h g p k _).2
  have i := Ten.in_I.mp p.1
  have j' := Ten.in_I.mp k.1
  simp only [Bool.false_eq_true,ite_false] at i j'
  rw [abs_lt]
  omega

end
end Gacs.Paper.Twenty
