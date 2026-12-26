module

public import Gacs.Paper.S14.AgeUnits

/-! Two independent guard restrictions on the
arguments of §§21.9–11. No recurrence or probabilistic
claim is made here. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (r : Time) (u : Input (Sprout s))

/-- From level three, the literal passive test
of p.137 prevents 14.16 from invoking Die at any
noncentral germ on the schedule (14.4). The two
other comparisons and the random bits are immaterial. -/
theorem stopped_attack (h : 2 ≤ s.n) (b : 1 ≤ r)
    (d : u.center.addr.val ≠ center s) (n : GSize s)
    (m : u.center.stageEnd = stageUntil u.center.stageStart n)
    (k : u.center.kind = .germ) (j : Bool) :
    germResponse u r j ≠ .die := by
  intro v
  have l : u.center.kind.live := by simp [k,Kind.live]
  exact noncentral _ n r h b d m ((germ_die _ _ _ l).mp v).2.2.1.1

/-- Conversely a noncentral donor qualifying by
the other tests passes the last active inequality
automatically on these same levels. -/
theorem active_unrestricted (x : Sprout s) (h : 2 ≤ s.n)
    (b : 1 ≤ r) (d : x.addr.val ≠ center s) :
    gActive x r ↔ gGrowing x.toCell := by
  refine ⟨And.left,fun q => ⟨q,?_⟩⟩
  have z : (x.age.val:Time) < x.stageEnd.val := by exact_mod_cast q.2
  have a := Nat.mul_le_mul_left s.plan.R (show x.size.val ≤ 5*s.Q by omega)
  rw [show s.plan.R * (5*s.Q) = 5*s.plan.R*s.Q by ring] at a
  have p : (s.plan.R:Time)*x.size.val ≤ 5*s.plan.R*s.Q := by exact_mod_cast a
  exact add_lt_add_of_lt_of_le z
    ((div_le_self zero_le (by norm_num : (1:Time) ≤ 10)).trans
      (p.trans (margin_blocks x r h b d)))

/-- In the startup projection every germ before
the first Purge has an exposed edge. No germ of
positive advertised size yet meets the 21.9 age
prerequisite. -/
theorem too_early (n : ℕ) (l : n < 264)
    (w : ℤ → WithWait s) (q : ∀ p, inGerm n (w p)) (p : ℤ)
    (g : 0 < (w p).size.val) :
    (∃ j, exposed (basis (onActors (atSeed w p))) j) ∧
      ¬(3*s.plan.R*(w p).size.val < (w p).age.val) := by
  obtain ⟨j,f,_⟩ := (has_purge 1 n (by exact l) w q p).2.2.1
  have a := (q p).2.2.1
  have b := (stage_positive (w p).size g).1
  norm_num [p₁,p₀] at a
  rw [mul_assoc]
  exact ⟨⟨j,f⟩,by omega⟩

end
end Gacs.Paper.Fourteen
