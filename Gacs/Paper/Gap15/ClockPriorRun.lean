module

public import Gacs.Paper.Gap15.ClockPriorLook

/-! G · §16.4 → §20.2. Induction over all actual lower switches closes the old-period bound through mixed Finish dates. Only an initial upper bound on time remaining is required. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Intact
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k d : ℕ}
  (r : j.Intact o a b)

include r
theorem carry (base : initial j o a b t)
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (now : j.priorCell o a ⟨x,v⟩) :
    splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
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
        (h : switch j.h y m) (p : j.priorCell o a ⟨y,m⟩) : splitBalance j.r j.h t ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h p
    have near (y : ℤ) (p : j.priorCell o a ⟨y,u⟩) : splitBalance j.r j.h t ⟨y,u⟩ 0 :=
      r.consult base (before.trans wu.le) (early.le.trans hi) p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact r.prior_call late hi stamp next lag wu.le un lim.le act now
      (prev x w before next.1 stamp) near

theorem bound (base : initial j o a b t) (lo : a ≤ v) (hi : v ≤ b)
    (now : j.priorCell o a ⟨x,v⟩) : v ≤ t := by
  have paid := r.consult base lo hi now (fun _ l h => r.carry base l (h.trans hi))
  exact le_self_add.trans paid

end Stage.Intact
end
end Gacs.Paper.Frontier
