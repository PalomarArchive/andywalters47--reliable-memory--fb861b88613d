module

public import Gacs.Paper.S14.Directions

/-! Pp.127–128 and 134. Two readings of “pointing
away” at the very center. Including the center on
both sides would remove the initial Purge, but is
incompatible with the size-one part of 13.14. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Cell s))

def inclusive (x : Cell s) (j : Bool) :=
  (if j then center s ≤ x.addr.val else x.addr.val ≤ center s)

def alternative (j : Bool) :=
  legitimate u.center j ∨
  (u.center.kind = .germ ∧ inclusive u.center j ∧
    (u.center.age.val < s.stop ∨ u.center.addr.val = germEnd s j))

/-- Away from the center the two germ conventions
agree in all directions and at all ages. -/
theorem same_away (k : u.center.addr.val ≠ center s) (j : Bool) :
    alternative u j ↔ legitimate u.center j := by
  have d : inclusive u.center j ↔ outward u.center j := by
    cases j <;> simp [inclusive,outward] <;> omega
  exact ⟨fun h => h.elim id (fun a => Or.inr (Or.inr (Or.inr ⟨a.1,d.mp a.2.1,a.2.2⟩))),
    Or.inl⟩

def smallException (n : ℕ) (quietSides : Prop) :=
  3 < n ∨ (n = 3 ∧ quietSides)

/-- For a singleton during expansion strict center
exclusion gives two exposed edges, inclusive protection
gives none, and the 13.14(a) exception about length
does not cover one or two regardless of neighbors. -/
theorem startup_edges (a : u.center.kind = .germ)
    (b : u.center.addr.val = center s) (f : u.center.age.val < s.stop)
    (d : ∀ j, ¬paired u j) :
    (∀ j, exposed u j ∧ alternative u j) ∧
    (∀ v, ¬smallException 1 v ∧ ¬smallException 2 v) ∧ 1 < s.Q := by
  have q := (stages s).1
  refine ⟨fun j => ⟨⟨by simp [Kind.live,a],d j,?_⟩,?_⟩,?_,by omega⟩
  · simp [legitimate,Kind.extension,a,outward,b]
  · exact Or.inr ⟨a,by simp [inclusive,b],Or.inl f⟩
  · intro v; norm_num [smallException]

/-- At a center at initial age zero, with a fixed
stage start at zero and a fresh March countdown, even
nondeterministic blockers of March leave all of its
first 132 reads at the coin test. -/
theorem repeated_coin (w : ℕ → Input (Sprout s))
    (g : ∀ n < p₁, (w n).center.kind = .germ ∧ (w n).center.addr.val = center s ∧
      (w n).center.stageStart.val = 0)
    (i : (w 0).center.age.val = 0)
    (m : ∀ n < p₁, (w (n+1)).center.age =
      (march (basis (onActors (w n))) (continuous p₁ n)).1.age)
    (n : ℕ) (l : n < p₁) :
    passDominant (w n) false ≠ passDominant (w n) true := by
  have z : ∀ k < p₁, (w k).center.age.val = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => i
    | succ k ih =>
      intro h
      have p := Nat.lt_of_succ_lt h
      have t := march_limit k (basis (onActors (w k))) (by
        change (w k).center.age.val ≤ _
        rw [ih p]
        exact Nat.zero_le _)
      rw [Nat.div_eq_of_lt h] at t
      rw [m _ p]; exact Nat.eq_zero_of_le_zero t
  obtain ⟨a,b,c⟩ := g n l
  exact (reads_coin _).mpr ⟨a,b,Fin.ext ((z n l).trans c.symm)⟩

end
end Gacs.Paper.Fourteen
