module

public import Gacs.Paper.S15.Second

/-! The numerical obstruction to the particular
two bounds appealed to on pp.148–149. This
does not assert that a specific skirting path
cannot exist by the other rules. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

/-- A single separation parameter cannot
simultaneously accommodate one complete Purge
action from a fresh timer at the slow speed,
and fit inside one full delay of the same size
at the fast speed. This holds for every positive
delay, even before a propagation allowance. -/
theorem price_conflict {d : ℕ} {u v t : Time}
    (p : 0 < d) (k : 0 < u) (q : u ≤ v)
    (a : (2*d:Time)*v ≤ t) (b : t ≤ d*u) : False := by
  have g : 0 < (d:Time)*u := mul_pos (by exact_mod_cast p) k
  have h : (d:Time)*u ≤ d*v := mul_le_mul_of_nonneg_left q zero_le
  rw [mul_assoc,two_mul] at a
  exact (lt_add_of_pos_right (d*v) (g.trans_le h)).not_ge (a.trans (b.trans h))

/-- Both passive opportunities used above
can arise as countdown phases on the same global
clock. On the first observation a fresh stream
has used 131 calls. The other has used 129.
Both have the prescribed phase before their
respective calls. No unproved state evolution
is inferred from those phases. -/
theorem distinct_phases :
    (waitStep true (continuous p₁ 131)).1 = true ∧
    (waitStep true (continuous p₁ 129)).1 = false ∧
    (waitStep true (continuous p₁ 130)).1 = false ∧
    (waitStep true (waitStep true (continuous p₁ 129)).2).2 = readyHeal := by
  refine ⟨(first_action (by decide : 131 < p₁)).mpr rfl,?_,?_,ready_phase⟩
  all_goals exact Bool.eq_false_iff.mpr (by rw [Ne, first_action (by decide)]; decide)

/-- The p.149 arithmetic would be sufficient
for at most one parental link on this short
interval if successive animations really were
separated on that scale. The printed counters
alone do not establish that separation. -/
theorem one_if_separated {a b u v d : Time} (k : u < a) (o : a+d ≤ b)
    (l : b ≤ v) (p : v ≤ u+d) : False :=
  (add_lt_add_left k d).not_ge (o.trans (l.trans p))

end
end Gacs.Paper.Fifteen
