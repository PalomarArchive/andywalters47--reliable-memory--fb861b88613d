module

public import Gacs.Paper.S17.EarliestLoss

/-! §17.2 → inPlace. Find the true pre-loss read, with an earlier-than-Purge read possible only on an original shoulder. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d) {u v t : Time} {i : ℕ}

/-- First enrolment follows or equals the purge date. A
subsequent read cannot have been pending across the activation
of a new member. -/
theorem Loss.time {z : Window p d} (f : z.Loss i u t) : z.a ≤ u := by
  rcases f.start.2.2 with ⟨e,_⟩|b
  · exact e.ge
  exact b.later.le

/-- A survivor from the initial row, or from a genuine
entrance, is continuously live up to the first loss, without
assuming any membership at the final switch itself. -/
theorem Loss.until {z : Window p d} (f : z.Loss i u t) (l : u ≤ v) (r : v < t) : z.here i v :=
  f.held _ _ f.start v l r

/-- The same guarded physical call causing the first loss
also supplies its old member throughout the pending interval.
An old call crossing the Purge date is separated explicitly. -/
theorem loss_read (past : z.recoveryPast) (room : z.sightTime) (tail : z.sightClear)
    (f : z.Loss i u t) :
    ∃ v, PhysicalRead z.j.A (z.site i) v t ∧ z.here i v ∧
      (u ≤ v ∨ (u = z.a ∧ v < z.a ∧ z.survivesAt i ∧ z.j.h (z.site i) v = z.j.h (z.site i) u)) := by
  have late : z.a ≤ u := f.time
  have test : z.look < t+z.j.M.P.upper :=
    ((show z.look ≤ z.a from z.warmed.symm ▸ le_self_add).trans late |>.trans_lt f.later).trans_le le_self_add
  have tested := (z.through_test past room tail f.start.1 test f.early).2
  obtain ⟨w,y,g,_⟩ := Thirteen.prior z.j.ground.regular.finite
    (zero_le.trans_lt f.later) f.step
  have lt := max_lt f.later g.1
  have mem : z.here i (max u w) := f.until (le_max_left _ _) lt
  have alive : (z.j.A.F (z.j.A.h (z.site i) (max u w))).kind.live := by
    rw [show (z.j.A.F _).kind = .member from mem]
    trivial
  have old := (z.j.ground.letters _ alive).1
  rw [Fourteen.throughout z.j.ground.regular.right g (le_max_right _ _) lt] at old
  obtain ⟨v,wv,k,h,eq,call⟩ := Fourteen.observation z.j.ground.tests z.j.ground.regular.right
    z.j.ground.regular.finite y g old tested
  have limit := (lt_add_of_pos_right v
    (div_pos z.j.M.P.pos (by norm_num) : 0 < z.j.M.P.lower/4)).trans_le k
  have act : PhysicalRead z.j.A (z.site i) v t :=
    ⟨limit,h,call,fun _ d a =>
      (Fourteen.throughout z.j.ground.regular.right g (wv.le.trans d) a).trans eq.symm,
      fun _ d a sw => a.not_ge (g.2.2 _ (wv.trans d) sw)⟩
  refine ⟨v,act,?_⟩
  rcases le_or_gt u v with l|e
  · exact ⟨f.until l limit,.inl l⟩
  have held := act.held u e.le f.later
  have start : z.here i v := by
    unfold here member
    rw [←held]
    exact f.until le_rfl f.later
  rcases f.start.2.2 with ⟨rfl,out⟩|en
  · exact ⟨start,.inr ⟨rfl,e,out,held.symm⟩⟩
  exact (act.stable u e f.later en.change).elim

end Window
end
end Gacs.Paper.Frontier
