module

public import Gacs.Paper.Frontier.ReceiptSideGoal

/-! §20.7. An intact work strip leaves at most one damaged
route in [x-2B*,x+3B*). On a direct strike use the struck point
itself as the anchor, covering the outer margins as well. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Gated
open Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Task)

theorem exposure : ExposureGoal := by
  intro p δ j e guard
  have wide (y : ℤ) (t : Time) (h : injury e y t) :
      hitAt j.s j.L j.h e.x e.a true y t := by
    refine ⟨Ten.in_I.mpr ?_,h.2⟩
    have ⟨l,r⟩ := h.1
    simp only [ite_true]
    omega
  have small : Thin e := by
    intro y t z u b c
    have near : 10*|y-z| < 44*(j.s.next.B:ℤ) := by
      have ⟨l,r⟩ := b.1
      have ⟨l',r'⟩ := c.1
      rcases abs_cases (y-z) with q|q <;> omega
    have := Twenty.grouped_grip j.r j.h guard (wide _ _ b) (wide _ _ c) near
    change |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2 ∧ _ at this
    have low : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    exact ⟨by omega,this.2⟩
  refine ⟨small,?_,?_⟩
  · intro cold
    have apart (y : ℤ) (t : Time) (k : injury e y t) :
        y < e.x ∨ e.x+(j.s.next.B:ℤ) ≤ y := by
      by_contra! a
      refine cold t ⟨y,Ten.in_I.mpr ?_,k.2⟩
      simp only [Bool.false_eq_true,ite_false]
      omega
    by_cases h : ∃ y t, injury e y t ∧ y < e.x
    · obtain ⟨y,t,wet,lt⟩ := h
      refine ⟨true,?_⟩
      intro z u b
      change z < e.x
      rcases apart z u b with h|h
      · exact h
      have v := (small _ _ _ _ wet b).1
      rw [abs_lt] at v
      have gap : 15*j.s.B ≤ j.s.next.B := by
        rw [(limits j.s).1]
        exact Nat.mul_le_mul_right _ (le_trans (by decide : 15 ≤ 210) (stages j.s).1)
      omega
    refine ⟨false,?_⟩
    intro y t k
    exact (apart y t k).resolve_left (fun b => h ⟨y,t,k,b⟩)
  · intro y t h z u k
    have i := Ten.in_I.mp h.1
    have l := Ten.in_I.mp k.1
    simp only [Bool.false_eq_true,ite_false,ite_true] at i l
    have b : hitAt j.s j.L j.h e.x e.a true y t :=
      ⟨Ten.in_I.mpr (by simp only [ite_true]; omega),h.2⟩
    have near : 10*|y-z| < 44*(j.s.next.B:ℤ) := by
      rcases abs_cases (y-z) with q|q <;> omega
    have := Twenty.grouped_grip j.r j.h guard b k near
    change |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2 ∧ _ at this
    have low : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    exact ⟨by omega,this.2⟩
end
end Gacs.Paper.Frontier.Gated
