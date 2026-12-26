module

public import Gacs.Paper.Frontier.ReceiptEarly

/-! §18.1. The previous period’s stronger early observation bounds a reader’s blind gap even with the full 3/2 dwell spread. The callback is the actual physical input at a subsequent switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Fourteen Fifteen Seventeen
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a b w u t v : Time}

theorem nextWithin (r : MemberRun A x a b) (low : a ≤ w) (room : w + A.M.P.upper ≤ b) :
    ∃ t, Seven.nextSwitch A.h x w t ∧ t ≤ w + A.M.P.upper := by
  have s₀ : up A.M A.h x (w+A.M.P.upper) := fun _ y e =>
    r.run.occupied _ (low.trans (le_of_add_le_add_right e)) (y.trans room)
  have s₁ : observed A.M A.h x (w+A.M.P.upper) := fun _ y e =>
    r.run.checks _ (low.trans (le_of_add_le_add_right e.le)) (y.trans room)
  obtain ⟨q,q₀,q₁,q₂⟩ := last_switch r.run.passed s₀ s₁ le_add_self
  let J := {t | w < t ∧ t ≤ w + A.M.P.upper ∧ switch A.h x t}
  have F : J.Finite := (r.run.finite x (w+A.M.P.upper)).subset fun _ e => e.2
  have Z : F.toFinset.Nonempty :=
    ⟨q,F.mem_toFinset.mpr ⟨lt_of_add_lt_add_right q₁,q₀,q₂⟩⟩
  let t := F.toFinset.min' Z
  have h₀ : t ∈ J := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨wt,tb,sw⟩ := h₀
  refine ⟨t,⟨wt,sw,?_⟩,tb⟩
  intro v l h
  by_contra! e
  exact e.not_ge (Finset.min'_le _ _ (F.mem_toFinset.mpr ⟨l,e.le.trans tb,h⟩))

theorem sample (r : MemberRun A x a b) (early : Quick A x a b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (low : a ≤ w) (room : w + 2*A.M.P.upper ≤ b) :
    ∃ u t, w < u ∧ u < w + 2*A.M.P.lower ∧ t ≤ w + 2*A.M.P.upper ∧
      switch A.h x t ∧ PhysicalRead A x u t := by
  rw [two_mul,←add_assoc] at room
  obtain ⟨z,start,time⟩ := nextWithin r low (le_self_add.trans room)
  have full := (add_le_add_left time A.M.P.upper).trans room
  obtain ⟨t,next,endAt⟩ := nextWithin r (low.trans start.1.le) full
  obtain ⟨u,j,e,c⟩ := call r early (low.trans start.1.le) (endAt.trans full) start.2.1 next
  have h : A.M.P.upper + A.M.P.lower/16 < 2*A.M.P.lower := by
    have d : (0:ℝ) < (A.M.P.lower:ℝ) := A.M.P.pos
    have p : 2*(A.M.P.upper:ℝ) ≤ 3*(A.M.P.lower:ℝ) := by exact_mod_cast ratio
    have m : (A.M.P.upper:ℝ) + (A.M.P.lower:ℝ)/16 < 2*(A.M.P.lower:ℝ) := by linarith
    exact_mod_cast m
  rw [two_mul A.M.P.upper,←add_assoc]
  refine ⟨u,t,start.1.trans j,e.trans_lt ?_,endAt.trans (add_le_add_left time _),next.2.1,c⟩
  exact (add_le_add_left time _).trans_lt (by rw [add_assoc];exact add_lt_add_right h w)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

