module

public import Cont.Rollover

/-! **Ages rise slowly.** Two changes of a live cell are a lower dwell apart. So the age of a member which is not frozen rises by at most
q in fewer than q lower dwells and one date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ}

theorem Window.slow_age (W : Window j z a N) (S : Ext.Site j (pt j z k) a N) (early : highN j.s ≤ m) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (mn : m ≤ n) (nN : n ≤ N) (on : ∀ i, m ≤ i → i ≤ n → claim j z k (date a i))
    (cold : ∀ i, m ≤ i → i ≤ n → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0) :
    ∃ q, rowAge j z a k n ≤ rowAge j z a k m+q ∧
      (q = 0 ∨ ∃ c, switch j.A.h (pt j z k) (date a c) ∧ m+1+(q-1)*lowN j.s ≤ c ∧ c ≤ n) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨0,le_rfl,.inl rfl⟩
  | succ n mn ih =>
    obtain ⟨q,le,h⟩ := ih (by omega) (fun i x y => on i x (by omega)) fun i x y => cold i x (by omega)
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · refine ⟨q,?_,h.imp id fun ⟨c,x,y,w⟩ => ⟨c,x,y,by omega⟩⟩
      have : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
      omega
    have sw := next_date same
    have cn := on n mn (by omega)
    have st := W.age_walk (by omega) nN k0 kQ cn (on (n+1) (by omega) le_rfl) (cold n mn (by omega))
    refine ⟨q+1,by omega,.inr ⟨n+1,sw,?_,le_rfl⟩⟩
    rcases h with rfl|⟨c,x,y,w⟩
    · simp only [zero_add,Nat.sub_self,Nat.zero_mul]; omega
    · have live : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
        rw [show (j.A.F _).kind = .member from cn.1]; trivial
      have far := S.spaced nN w x sw live
      rcases Nat.eq_zero_or_pos q with rfl|q0
      · simp only [zero_add,Nat.sub_self,Nat.zero_mul]; omega
      · obtain ⟨q,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
        simp only [Nat.add_sub_cancel] at y ⊢
        have : (q+1)*lowN j.s = q*lowN j.s+lowN j.s := by ring
        omega

/-- In r lower dwells the age rises by r at most. -/
theorem Window.slow_by (W : Window j z a N) (S : Ext.Site j (pt j z k) a N) (early : highN j.s ≤ m) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (mn : m ≤ n) (nN : n ≤ N) (on : ∀ i, m ≤ i → i ≤ n → claim j z k (date a i))
    (cold : ∀ i, m ≤ i → i ≤ n → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0) {r : ℕ} (soon : n ≤ m+r*lowN j.s) :
    rowAge j z a k n ≤ rowAge j z a k m+r := by
  obtain ⟨q,le,h⟩ := W.slow_age S early k0 kQ mn nN on cold
  rcases h with rfl|⟨c,_,x,y⟩
  · omega
  have : q-1 < r := by
    by_contra! g
    have := Nat.mul_le_mul_right (lowN j.s) g
    omega
  omega

end
end Gacs.Paper.SteadyBirth
