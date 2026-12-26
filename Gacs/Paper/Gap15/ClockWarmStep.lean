module

public import Gacs.Paper.Gap15.ClockWarmRead

/-! G · §16.4 → §20.2. Induction on the true integer switch dates. One initial payment covers any number of subsequent physical extension births up to the early cutoff. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.EarlyStrip
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k d : ℕ}
  (r : j.EarlyStrip o a b i)


include r
theorem carry (base : first j o a b t k d)
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (now : j.beforeCut o x v) :
    j.bank t k d x v := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (n:Time) (margin j a) with small|late
    · exact base x n lo small hi now
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,paid⟩ := j.late_prior r.dry (deep late) hi now.1 next
    obtain ⟨_,g⟩ := j.clear_view r.dry _ _ (deep late) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have before : a ≤ w := le_self_add.trans paid.le
    have prev (y : ℤ) (m : Time) (first : a ≤ m) (short : m < n)
        (h : switch j.h y m) (p : j.beforeCut o y m) : j.bank t k d y m := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h p
    have near (y : ℤ) (p : j.beforeCut o y u) : Timed j.r j.h t ⟨y,u⟩ k d :=
      r.consult base (before.trans wu.le) (early.le.trans hi) p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    rcases r.ordinary_or_birth late hi now stamp next with old|⟨sl,arm⟩
    · exact j.before_charge next lag wu.le early lim act old now.1
        (fun r => prev x w before next.1 stamp ⟨r,old.2.2.2⟩) near
    have idle : (j.data x u).kind = .latent := by
      change j.h x u = j.h x w at eq
      unfold data at sl ⊢
      rwa [eq]
    exact j.before_birth early lim act idle now arm near

theorem run (base : first j o a b t k d)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.beforeCut o x v) :
    Timed j.r j.h t ⟨x,v⟩ k d :=
  r.consult base lo hi now (fun _ l h => r.carry base l (h.trans hi))

end Stage.EarlyStrip
end
end Gacs.Paper.Frontier
