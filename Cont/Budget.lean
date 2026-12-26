module

public import Cont.Outcome
public import Cont.Clearing2

/-! **The time sum.** One opening and one full life of a settled row take less than 2.06 upper periods. The waits which are counted in
colony widths do not matter: a period has more than 5·10¹³ ages per pitch. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d}

/-- The ages of a period, per pitch, and the lower dwells of an upper period. -/
theorem period_size (F : funded j.s) (K : 4096 ≤ j.s.plan.K) :
    200000000000000*j.s.Q ≤ j.s.U ∧ ∃ f, lowN j.s.next = lowN j.s*f ∧ 131999*j.s.U ≤ 1000*f := by
  have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
  have c2 : 2*(shrinkAges+expandAges) = 26400000000 := by decide
  rw [c2] at h
  have per : lowN j.s.next = lowN j.s*Eleven.loFactor j.s.plan.R j.s.n := rfl
  have el := Twelve.elapsed j.s
  have Q1 : Eleven.Q j.s.plan.R j.s.n = j.s.Q := rfl
  have PP : 1 ≤ Eleven.P j.s.plan.R j.s.n := by
    rw [(Eleven.pack_eq j.s.plan j.s.n).1]
    exact Nat.one_le_pow _ _ (by have := j.s.plan.wide; omega)
  have lo : Eleven.U j.s.plan.R j.s.n = Eleven.loFactor j.s.plan.R j.s.n+j.s.plan.R*j.s.Q := by
    unfold Eleven.U Eleven.loFactor
    rw [Q1]
    obtain ⟨k,e⟩ : ∃ k, Eleven.P j.s.plan.R j.s.n = k+1 := ⟨_,(Nat.sub_add_cancel PP).symm⟩
    rw [e,Nat.add_sub_cancel]
    ring
  have PN : 1 ≤ j.s.next.P := by
    by_contra z
    rw [show j.s.next.P = 0 by omega] at h
    omega
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.plan.R*j.s.next.P*j.s.Q := ⟨_,rfl⟩
  have X1 : 26400000000*j.s.Q ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ h
  have X2 : j.s.plan.R*j.s.Q ≤ X := by
    rw [eX]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ PN)
  have eU : j.s.U = (2*j.s.plan.K+1)*X+13*j.s.Q := by
    rw [eX]
    unfold Level.U Level.stop Level.growing Level.process Level.compute
    ring
  have big := Nat.mul_le_mul_right X (show 8193 ≤ 2*j.s.plan.K+1 by omega)
  have p1 : p₁ = 132 := rfl
  rw [p1] at el
  exact ⟨by omega,_,per,by omega⟩

/-- One opening and one full life of a settled row in upper dwells: 264 for each age of the period, and a number of colony widths. -/
theorem budget_sum (F : funded j.s) (wide : 160000000000000000 ≤ j.s.Q) :
    openN j+leaveN j+10*highN j.s ≤ (264*j.s.U+6000000000000*j.s.Q)*highN j.s := by
  have w0 : warmup j = 50*highN j.s := rfl
  have w1 : Window.seekN j = (98000000000*j.s.Q)*highN j.s := by unfold Window.seekN; ring
  have w2 : cutN j = (1000000000*j.s.Q)*highN j.s := by unfold cutN; ring
  have w3 : healN j = 8151000000000*highN j.s := rfl
  have w4 : topN j ≤ (132*(13200000000*j.s.Q+j.s.Q)+737*j.s.Q+2)*highN j.s := by
    unfold topN
    refine Nat.mul_le_mul_right _ ?_
    have f := F.fit
    have e1 : expandAges = 3000000000 := rfl
    have e2 : shrinkAges = 10200000000 := rfl
    rw [e1,e2] at f
    have g1 : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
    have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
    omega
  have w5 : (j.s.Q+1)*(136*highN j.s) = (136*j.s.Q+136)*highN j.s := by ring
  have w6 : j.s.Q*(266*highN j.s) = (266*j.s.Q)*highN j.s := by ring
  unfold openN leaveN roundN mendN rollN passN spentN stripN
  rw [w0,w1,w2,w3,w5,w6]
  generalize highN j.s = h at *
  generalize topN j = t at *
  obtain ⟨x,hx⟩ : ∃ x, x = 132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300 := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, y = 132*(j.s.U-2)+1550*j.s.Q+1300 := ⟨_,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v, v = 132*(13200000000*j.s.Q+j.s.Q)+737*j.s.Q+2 := ⟨_,rfl⟩
  rw [← hx,← hy]
  rw [← hv] at w4
  have tot : x+y+3*v+197002000000*j.s.Q+40755000010000 ≤ 264*j.s.U+6000000000000*j.s.Q := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right h tot)
  have e : (x+y+3*v+197002000000*j.s.Q+40755000010000)*h =
      x*h+y*h+3*(v*h)+197002000000*(j.s.Q*h)+40755000010000*h := by ring
  rw [e]
  have e1 : 266*j.s.Q*h = 266*(j.s.Q*h) := by ring
  have e2 : 98000000000*j.s.Q*h = 98000000000*(j.s.Q*h) := by ring
  have e3 : 1000000000*j.s.Q*h = 1000000000*(j.s.Q*h) := by ring
  have e4 : (136*j.s.Q+136)*h = 136*(j.s.Q*h)+136*h := by ring
  rw [e1,e2,e3,e4]
  omega

/-- The upper period in upper dwells: 132 for each age, and R colony widths. -/
theorem high_next (j : Stage p d) : highN j.s.next = highN j.s*(132*j.s.U+j.s.plan.R*j.s.Q) := by
  have hi : highN j.s.next = highN j.s*Eleven.hiFactor j.s.plan.R j.s.n := rfl
  have el := Twelve.elapsed j.s
  have Q1 : Eleven.Q j.s.plan.R j.s.n = j.s.Q := rfl
  have hf : Eleven.hiFactor j.s.plan.R j.s.n = Eleven.U j.s.plan.R j.s.n+j.s.plan.R*j.s.Q := by
    unfold Eleven.U Eleven.hiFactor
    rw [Q1]
    ring
  have p1 : p₁ = 132 := rfl
  rw [hi,hf,el,p1]

theorem ripe_num (U Q : ℕ) : 2819+(132*(U-Q)+1550*Q+1300) ≤ 132*U+1550*Q+4119 := by omega

theorem sharp_num {o X Y Z rp s : ℕ} (sum : o ≤ 264*X+6000000000000*Y) (big : 10000000000000000*Y ≤ Z)
    (ripe : rp ≤ 132*X+1550*Y+s) (small : s ≤ Y) :
    o+10000000000000000*Y ≤ 2*(132*X+Z) ∧ rp+5000000000000000*Y ≤ 132*X+Z := by
  constructor <;> omega

/-- **The sharp time sum.** One opening and one full life of a settled row take less than two upper periods, with 10¹⁶ colony
widths of upper dwells to spare; and a row is ripe within one upper period, with half as much to spare. -/
theorem budget_sharp (F : funded j.s) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R)
    (wide : 160000000000000000 ≤ j.s.Q) :
    openN j+leaveN j+10000000000000000*(j.s.Q*highN j.s) ≤ 2*highN j.s.next ∧
      ripeN j+5000000000000000*(j.s.Q*highN j.s) ≤ highN j.s.next := by
  have _ := K
  have sum := (Nat.le_add_right (openN j+leaveN j) (10*highN j.s)).trans (budget_sum F wide)
  have e1 : (264*j.s.U+6000000000000*j.s.Q)*highN j.s = 264*(j.s.U*highN j.s)+6000000000000*(j.s.Q*highN j.s) := by ring
  have e2 : highN j.s*(132*j.s.U+j.s.plan.R*j.s.Q) = 132*(j.s.U*highN j.s)+j.s.plan.R*(j.s.Q*highN j.s) := by ring
  have e3 : (132*j.s.U+1550*j.s.Q+4119)*highN j.s = 132*(j.s.U*highN j.s)+1550*(j.s.Q*highN j.s)+4119*highN j.s := by ring
  have big := Nat.mul_le_mul_right (j.s.Q*highN j.s) R
  have ripe : ripeN j ≤ (132*j.s.U+1550*j.s.Q+4119)*highN j.s := by
    unfold ripeN
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (ripe_num _ _)
  have small : 4119*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (le_trans (by norm_num) wide)
  rw [e3] at ripe
  rw [e1] at sum
  rw [high_next,e2]
  exact sharp_num sum big ripe small

end
end Gacs.Paper.SteadyBirth
