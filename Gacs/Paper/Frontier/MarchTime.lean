module

public import Gacs.Paper.Frontier.MarchDebt

/-! §16.4 → §18.1. Induct on actual switch dates, keeping the
whole unused part of the work period on both sides of the bound.
No age-zero exclusion is imposed on the central row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000
namespace EarlyStrip
variable (r : j.EarlyStrip o a b i)

def startCost (j : Stage p e) (o : ℤ) (a b t : Time) :=
  ∀ x v, a ≤ v → v ≤ EarlyStrip.margin j a → v ≤ b →
    j.beforeCut o x v → balance j.r j.h t ⟨x,v⟩ (j.calls x v)

include r
theorem consultRelative (base : startCost j o a b t)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.beforeCut o x v)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      j.beforeCut o x w → balance j.r j.h t ⟨x,w⟩ (j.calls x w)) :
    balance j.r j.h t ⟨x,v⟩ 0 := by
  by_cases h : v ≤ EarlyStrip.margin j a
  · exact (base x v lo h hi now).at_read le_self_add (march_range _).1 rfl rfl
  have early := EarlyStrip.deep (lt_of_not_ge h)
  have g : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ early hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (g.le.trans near.le))) sv sw
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq 0
  have before : j.beforeCut o x s := by
    refine ⟨?_,?_⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2
  exact (paid before).at_read near.le (march_range _).1 level.symm rad.symm



theorem carryRelative (base : startCost j o a b t)
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (now : j.beforeCut o x v) :
    balance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (n:Time) (EarlyStrip.margin j a) with small|late
    · exact base x n lo small hi now
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,paid⟩ := j.late_prior r.dry (EarlyStrip.deep late) hi now.1 next
    obtain ⟨_,g⟩ := j.clear_view r.dry _ _ (EarlyStrip.deep late) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have before : a ≤ w := le_self_add.trans paid.le
    have prev (y : ℤ) (m : Time) (first : a ≤ m) (short : m < n)
        (h : switch j.h y m) (p : j.beforeCut o y m) : balance j.r j.h t ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h p
    have near (y : ℤ) (p : j.beforeCut o y u) : balance j.r j.h t ⟨y,u⟩ 0 :=
      r.consultRelative base (before.trans wu.le) (early.le.trans hi) p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact relativeCost r late hi stamp next lag wu.le early lim.le act now
      (prev x w before next.1 stamp) near


theorem paid (base : startCost j o a b t) (lo : a ≤ v) (hi : v ≤ b)
    (now : j.beforeCut o x v) : balance j.r j.h t ⟨x,v⟩ 0 :=
  r.consultRelative base lo hi now (fun _ l h => r.carryRelative base l (h.trans hi))

end EarlyStrip
end
end Gacs.Paper.Frontier.Stage
