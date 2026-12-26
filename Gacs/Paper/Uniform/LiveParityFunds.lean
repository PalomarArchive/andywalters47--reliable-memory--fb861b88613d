module

public import Gacs.Paper.Uniform.LiveParityFit
public import Gacs.Paper.Uniform.LiveFunding

/-! §11.6 → §19.1. The full fixed literal text, K, and any
external lower cutoff are chosen first. Then one power of three
suffices for §21 and for this control, utility and Rand stripe
within the complete real mailbox complement at every height. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve Eleven Frontier Template Access Desk
open scoped Template.Eval
namespace Height

def scalarPrice (f h : ℕ) := Fabric.multiplier (Store.coefficient f h) h * 64000

theorem scalar (s : Level) (ok : Scale s.plan r)
    (paid : funded s.plan) (f : ℕ) (big : scalarPrice f s.plan.h ≤ s.plan.a) :
    stem f s + 1 ≤ checks s * (54*s.P) := by
  let M := Fabric.multiplier (Store.coefficient f s.plan.h) s.plan.h
  have p : 0 < s.plan.a := by have := s.plan.wide;omega
  have e : s.plan.a * M * 64000 ≤ s.plan.R := by
    rw [ok.rate,Nat.mul_assoc]
    calc
      _ ≤ s.plan.a * s.plan.a := Nat.mul_le_mul_left _ big
      _ ≤ 210*s.plan.a^5 :=
        (show s.plan.a*s.plan.a ≤ s.plan.a^5 by
          rw [← sq]; exact Nat.pow_le_pow_right p (by decide)).trans
          (Nat.le_mul_of_pos_left _ (by decide))
  have w := Fabric.all_levels s paid _ e
  have y : stem f s + 1 ≤ Upper.total s (slots f s) := by
    change stem f s + 1 ≤ stem f s + (3+_)
    omega
  have z : stem f s + 1 ≤ M*(Fabric.basis s + 1)^3 :=
    (y.trans (Fabric.linear s (slots f s) _ (Store.affordable s f))).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have h : stem f s + 1 ≤ Live.span s := by
    apply Nat.le_of_mul_le_mul_left _ p
    rw [extent]
    rw [Nat.mul_assoc] at w
    exact (Nat.mul_le_mul_left _ z).trans w
  have room : 1 ≤ Twenty.mailCount s := by
    have v := ok.boxes
    unfold Twenty.mailCount
    omega
  rw [← even s ok]
  exact h.trans (Nat.le_mul_of_pos_left _ room)

theorem supported (v : Writer) (A K f M : ℕ) (p : 0 < K) (L : ℝ) (l : 0 ≤ L) :
    ∃ g : Eleven.Layout, ∃ r, Scale g r ∧ g.K = K ∧ g.h = 129 ∧
      M ≤ g.R ∧ funded g ∧ Fabric.threshold (v.rules calls) A g.h ≤ g.R ∧
      scalarPrice f g.h ≤ g.a ∧ L * Real.log g.R ≤ (g.a:ℝ)^2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (30*L)
  let H := Fabric.threshold (v.rules calls) A 129
  let r := j + 258 + M + H + (132*(2*K+1)+1717) + scalarPrice f 129
  let a := 3^r
  have up : r ≤ a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) r)
  obtain ⟨u,b,c,d,v₀,w⟩ : 258 ≤ a ∧ M ≤ a ∧ H ≤ a ∧
      132*(2*K+1)+1717 ≤ a ∧ j ≤ a ∧ scalarPrice f 129 ≤ a := by unfold r at up;omega
  let g := Eleven.polynomial a K 129 (by omega) p (by decide) (by omega)
  have h : a ≤ g.R := g.bounded
  refine ⟨g,r,⟨rfl,rfl,u,le_rfl⟩,rfl,rfl,b.trans h,d.trans h,c.trans h,w,?_⟩
  change L * Real.log ((210*a^5:ℕ):ℝ) ≤ (a:ℝ)^2
  have t : (258:ℝ) ≤ a := by exact_mod_cast u
  have ap : 0 < (a:ℝ) := by linarith
  have b' : 30*L ≤ (a:ℝ) := hj.le.trans (by exact_mod_cast v₀)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have h' : Real.log 210 + 5*Real.log a ≤ 30*(a:ℝ) := by
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 210),Real.log_le_self ap.le]
  exact (mul_le_mul_of_nonneg_left h' l).trans (by
    rw [sq,mul_left_comm]
    linarith [mul_le_mul_of_nonneg_right b' ap.le])

end Height


end
end Gacs.Paper.Uniform.Live.Parity

