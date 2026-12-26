module

public import Gacs.Paper.Frontier.OpeningCutGoal

/-! A certified lower letter of the message colour survives
outside any allowed seven-span gap. This uses only the incoming
strip and the size inequalities, never an assumption about where
an upper cell will be born. -/

@[expose] public section

namespace Gacs.Paper.Frontier.OpeningCut
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Lift21
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {δ : ℝ} (r : Rise p δ)

set_option maxHeartbeats 800000

def padded : Cut :=
  let l := r.localInput.initial.choose
  ⟨l,l+7*Lift21.span p.plan r.n⟩

theorem padded_width : (padded r).hi-(padded r).lo = 7*Lift21.span p.plan r.n := by
  simp only [padded];omega

theorem ready : proper r (padded r) := by
  obtain ⟨h,_,size,_,init⟩ := r.localInput.initial.choose_spec
  refine ⟨(padded_width r).le,?_⟩
  rintro y ⟨l,k,m⟩
  exact init y l k (m.imp_right (fun v => (sub_le_iff_le_add'.mp size).trans v))

theorem ink (big : 2*SelfOrg.cost ≤ p.plan.R) (z : Cut) (ok : proper r z) :
    ∃ y d, outsideGap (b:=p.base) r.n r.x z.lo z.hi y ∧
      across p.plan r.n y y ∧
      see (shown p.orbit) r.n r.w y (start p.plan r.n) = some d ∧ d.color = r.m.msg := by
  let f := p.plan
  let n := r.n
  let x := r.x
  have pos : 0 < (B f.R n:ℤ) := by exact_mod_cast (scales_pos f.large n).1
  have ratio : 21 * Lift21.span f n < (B f.R (n+1):ℤ) := by
    have h := (base_factors f.large n).1
    have k : 21*C₁ < Q f.R n :=
      lt_of_lt_of_le (by decide : 21*C₁ < 2*SelfOrg.cost) (big.trans h)
    have p₀ := Nat.mul_lt_mul_of_pos_right k (scales_pos f.large n).1
    unfold Lift21.span
    rw [←mul_assoc,show B f.R (n+1) = B f.R n * Q f.R n from rfl,mul_comm (B f.R n)]
    exact_mod_cast p₀
  have scale : 23 * (B f.R n:ℤ) ≤ B f.R (n+1) := by
    rw [show B f.R (n+1) = B f.R n * Q f.R n from rfl,mul_comm (B f.R n)]
    exact_mod_cast Nat.mul_le_mul_right (B f.R n)
      (f.large.trans (base_factors f.large n).1)
  have width : z.hi-z.lo ≤ 7*Lift21.span f n := ok.1
  have focus : ∃ a : ℤ, x ≤ a ∧ a ≤ x+B f.R (n+1) ∧
      (a+8*(B f.R n:ℤ) ≤ z.lo ∨ z.hi ≤ a) := by
    by_cases l : x+8*(B f.R n:ℤ) ≤ z.lo
    · exact ⟨x,le_rfl,by omega,.inl l⟩
    · exact ⟨x+B f.R (n+1),by omega,le_rfl,.inr (by omega)⟩
  obtain ⟨a,l,u,out⟩ := focus
  let c := a+4*(B f.R n:ℤ)
  have clear (v : ℤ) (near : |v-c| < 3*(B f.R n:ℤ)) :
      outsideGap (b:=p.base) n x z.lo z.hi v := by
    rw [abs_lt] at near
    change left f n x ≤ v ∧ v+(B f.R n:ℤ) ≤ right f n x ∧
      (v+(B f.R n:ℤ) ≤ z.lo ∨ z.hi ≤ v)
    unfold c at near
    refine ⟨?_,?_,by omega⟩
    · unfold Lift21.left
      exact le_trans (sub_le_self _ (by positivity)) (by omega)
    · unfold Lift21.right
      have g : 0 ≤ (Lift21.guard:ℤ)*(B f.R (n+1):ℤ) := by positivity
      rw [add_mul];omega
  obtain ⟨v,d,near,seen⟩ := (ok.2 c (clear c (by simp;omega))).1.1
  have on := clear v near
  have same : across f n v v := by simpa [SelfOrg.across] using pos
  have date : recent f n (start f n) (start f n) := by
    have high := (scales_pos f.large n).2.2
    exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  exact ⟨v,d,on,same,seen,(ok.2 _ on).1.2.2 _ _ _ same date seen⟩

end
end Gacs.Paper.Frontier.OpeningCut
