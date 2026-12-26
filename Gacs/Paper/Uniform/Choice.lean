module

public import Gacs.Paper.Uniform.Supported
public import Gacs.Paper.S11.Choice

/-! I → §11.6. Use the same polynomial schedule that pays
the §21 margin. The syntax, utility coefficient, number of
wide fields, K and independent lower cutoff precede this
choice. None is selected from the resulting R. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Frontier Template
noncomputable section

/-- All-level scalar execution budget and complete simultaneous
letter occupation for each actual allowed utility width. -/
def fitsAll (P : Nine.Rules) (A : ℕ) (g : Eleven.Layout) : Prop :=
  ∀ (n u : ℕ), let s : Level := ⟨g,n⟩
    affordable A s u →
      Binary.width s.next + Upper.aux s (layout s u) + 1 ≤ cap g (n+1) ∧
      (bill P A s (layout s u)).space+1 ≤ s.Q ∧
      3*(bill P A s (layout s u)).time ≤ s.Q

theorem fits_all (P : Nine.Rules) (A : ℕ) (g : Eleven.Layout)
    (f : funded g) (r : threshold P A g.h ≤ g.R) :
    fitsAll P A g := by
  intro n u s h
  exact ⟨letter s u A h (max_le_iff.mp r).1,paid P A s (layout s u) h f r⟩

/-- Keep the logarithmic growth margin of Eleven.choose_all
with h fixed exactly. In particular the finite cutoff for the
interpreter includes *the same* program's full literal text. -/
theorem simultaneous (v : Writer) (A K m M : ℕ) (p : 0 < K) (L : ℝ) (l : 0 ≤ L) :
    ∃ g : Eleven.Layout, g.K = K ∧ g.h = 2*m+1 ∧ 2*g.h ≤ g.a ∧
      g.R = 210*g.a^5 ∧ M ≤ g.R ∧ funded g ∧
      threshold (v.rules calls) A g.h ≤ g.R ∧
      fitsAll (v.rules calls) A g ∧ L * Real.log g.R ≤ (g.a:ℝ)^2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (30*L)
  let H := threshold (v.rules calls) A (2*m+1)
  let a := j + 9 + 4*m + 2 + M + H + (132*(2*K+1)+1717)
  have w : 9 ≤ a := by unfold a; omega
  have u : 4*m+2 ≤ a := by unfold a; omega
  let g := Eleven.polynomial a K (2*m+1) w p (by omega) (by omega)
  have h : a ≤ g.R := g.bounded
  have b : M ≤ a ∧ 132*(2*K+1)+1717 ≤ a ∧ j ≤ a ∧ H ≤ a := by unfold a; omega
  have f : funded g := b.2.1.trans h
  have r : threshold (v.rules calls) A g.h ≤ g.R := b.2.2.2.trans h
  refine ⟨g,rfl,rfl,show 2*(2*m+1) ≤ a by omega,rfl,
    b.1.trans h,f,r,fits_all _ _ _ f r,?_⟩
  change L * Real.log ((210*a^5:ℕ):ℝ) ≤ (a:ℝ)^2
  have t : (9:ℝ) ≤ a := by exact_mod_cast w
  have ap : 0 < (a:ℝ) := by linarith
  have b' : 30*L ≤ (a:ℝ) := hj.le.trans (by exact_mod_cast b.2.2.1)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have d : Real.log 210 + 5*Real.log a ≤ 30*(a:ℝ) := by
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 210),Real.log_le_self ap.le]
  exact (mul_le_mul_of_nonneg_left d l).trans (by
    rw [sq,mul_left_comm]
    linarith [mul_le_mul_of_nonneg_right b' ap.le])

end
end Gacs.Paper.Uniform.Fabric
