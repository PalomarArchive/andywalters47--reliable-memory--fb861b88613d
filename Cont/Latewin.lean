module

public import Cont.Fullwin

/-! **The window of five periods, after two periods.** At most two hits meet the ground of the target in the window, and the
five periods suffice in each order of the hits (`Fullwin.late`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {l : Bool} {s u v q q' W B : ℕ}

theorem most2 (a b : ℕ) : ∃ M, a ≤ M ∧ b ≤ M ∧ (M = a ∨ M = b) := ⟨max a b,by omega,by omega,by omega⟩
theorem most3 (a b c : ℕ) : ∃ M, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ (M = a ∨ M = b ∨ M = c) := ⟨max a (max b c),by omega,by omega,by omega,by omega⟩
theorem most4 (a b c d : ℕ) : ∃ M, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M ∧ (M = a ∨ M = b ∨ M = c ∨ M = d) :=
  ⟨max (max a b) (max c d),by omega,by omega,by omega,by omega,by omega⟩

theorem next_hit (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ) (u v : ℕ) :
    calmOn j x u v ∨ ∃ q, u ≤ q ∧ q < v ∧ struckAt j x q ∧ calmOn j x u q := by
  by_cases ex : ∃ q, u ≤ q ∧ struckAt j x q
  · have sp := Nat.find_spec ex
    have mi : ∀ i, u ≤ i → i < Nat.find ex → ¬struckAt j x i := fun i i1 i2 h => Nat.find_min ex i2 ⟨i1,h⟩
    rcases Nat.lt_or_ge (Nat.find ex) v with h|h
    · exact .inr ⟨_,sp.1,h,sp.2,mi⟩
    · exact .inl fun i i1 i2 => mi i i1 (by omega)
  · exact .inl fun i i1 _ h => ex ⟨i,i1,h⟩

/-- Three hits take five periods. -/
theorem hits_far {A : Time} (G : tests2 j x A) {q₁ q₂ q₃ : ℕ} (h1 : struckAt j x q₁) (h2 : struckAt j x q₂) (h3 : struckAt j x q₃)
    (a1 : A < (q₁:Time)+2*j.s.next.high) (d1 : q₁+16*highN j.s ≤ q₂) (d2 : q₂+16*highN j.s ≤ q₃) (last : ((q₃+1:ℕ):Time) ≤ A+5*j.s.next.high) :
    q₁+5*highN j.s.next ≤ q₃ := by
  have H := highN_pos j
  obtain ⟨t₁,b1,c1,k1⟩ := h1
  obtain ⟨t₂,b2,c2,k2⟩ := h2
  obtain ⟨t₃,b3,c3,k3⟩ := h3
  have step {q q' : ℕ} {t t' : Time} (c : t < q+1) (b : (q':Time) ≤ t') (d : q+16*highN j.s ≤ q') : t+15*j.s.high ≤ t' := by
    refine le_trans ?_ b
    refine (add_le_add_left c.le _).trans ?_
    rw [← high_cast]
    exact_mod_cast (by omega : q+1+15*highN j.s ≤ q')
  have := G.three (a1.trans_le (add_le_add_left b1 _)) k1 k2 k3 (step c1 b2 d1) (step c2 b3 d2) (c3.le.trans (by exact_mod_cast last))
  have fin : ((q₁+5*highN j.s.next:ℕ):Time) < ((q₃+1:ℕ):Time) := by
    push_cast
    rw [high_cast]
    exact (add_le_add_left b1 _).trans_lt (this.trans_lt c3)
  have : q₁+5*highN j.s.next < q₃+1 := by exact_mod_cast fin
  omega

theorem calmOn.strip {a N : ℕ} (C : calmOn j x u v) (F : funded j.s) (ua : u+57000003*highN j.s ≤ a) (room : a+N+tailN j+3*highN j.s < v) :
    Dryzone j x a N ((u+3*highN j.s:ℕ):Time) := by
  have H := highN_pos j
  refine C.zone F (by omega) (fun t ht => ?_) ?_ (by omega)
  · push_cast at ht
    rw [high_cast] at ht
    exact (lt_of_add_lt_add_right ht).le
  · rw [← high_cast]; unfold date; exact_mod_cast (by omega : u+3*highN j.s+57000000*highN j.s ≤ a+0)

end
end Gacs.Paper.SteadyBirth
