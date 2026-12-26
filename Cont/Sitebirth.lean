module

public import Cont.Fewcells
public import Cont.Struck3
public import Cont.Marked

/-! **A new claim at one clean pitch comes from a neighbour.** `Window.newborn` needs tests at all pitches of the row. Here one clean
pitch is enough. So a claim spreads by at most one pitch in a quarter of a lower dwell, and only through clean pitches next to a claim. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k c : ℤ} {a N n m w : ℕ} {x : ℤ}

/-- The address of a member. -/
theorem member_range {t : Time} (m : member j.A x t) : 0 ≤ rawAt j x t ∧ rawAt j x t < j.s.Q := by
  have e : pt j (x-rawAt j x t*j.s.B) (rawAt j x t) = x := by unfold pt; ring
  refine claim_range (j := j) (z := x-rawAt j x t*j.s.B) (t := t) ⟨?_,?_⟩
  · rw [e]; exact m
  · rw [e]; rfl

/-- As `Site.follows`, with the lag. -/
theorem Site.follows_lag (S : Site j x a N) (nN : n+1 ≤ N) (ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n))
    (live : (j.A.F (j.A.h x (date a (n+1)))).kind.live) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ j.A.h x u = j.A.h x (date a n) ∧ u+j.A.M.P.lower/4 ≤ date a (n+1) := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos (step_switch ch)
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have old : j.A.M.L.present (j.A.h x w) := by
    rcases Fifteen.prior_live j.A g test.1 live with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact (pos.ne' q).elim
    have pred₀ : leftValue j.A.h x (date a (n+1)) (j.A.h x w) :=
      ⟨w,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next old test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  have r : PhysicalRead j.A x u (date a (n+1)) :=
    ⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
      fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩
  refine ⟨u,r,?_,lag⟩
  rcases le_total u (date a n) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self n))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = n := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

end
end Gacs.Paper.SteadyBirth
