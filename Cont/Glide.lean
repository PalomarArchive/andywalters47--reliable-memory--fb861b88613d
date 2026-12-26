module

public import Cont.Recut

/-! **A healed row glides into its new period.** Its pitches are in the first Q ages or in the last Q+3, and some exit sites are
spared. The ages of a row which is not frozen only rise or begin again, so this stays so, these sites are not retired, and the row stays
whole until it is young or another exit site is retired. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m w₀ b m₀ : ℕ}

theorem Window.glides (W : Window j z a N) (T : Thaws j z a N) (late : 43*highN j.s ≤ w₀) (wm : w₀+2818*highN j.s ≤ m₀)
    (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i)
    (band : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m₀ ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3))
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3))
    (size : 1000 ≤ j.s.Q) (P : Bool → Prop) (sp : ∀ x, P x → ∀ i, m₀ ≤ i+highN j.s → i ≤ m₀ → spared j z (exitSite j x) a (j.s.Q+3) i) :
    ∀ n, m₀ ≤ n → n ≤ N → (∀ i, m₀ ≤ i → i < n → ¬young j z a i) →
      (∀ i, m₀ ≤ i → i < n → ∀ x, ¬P x → claim j z (exitSite j x) (date a (i+1))) → whole j z a n ∧
      (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k n+(j.s.Q+3)) ∧
      ∀ x, P x → spared j z (exitSite j x) a (j.s.Q+3) n := by
  have two := two_le j
  have Q3 := (stages j.s).1
  have H := highN_pos j
  have B := big_age W.fund
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro mn nN no other
  rcases Nat.eq_or_lt_of_le mn with rfl|mn
  · exact ⟨pre _ (by omega) le_rfl,band,fun x h => sp x h _ (by omega) le_rfl⟩
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  have old (i : ℕ) (mi : m₀ ≤ i) (iN : i ≤ n) := ih i (by omega) mi (by omega) (fun i' x y => no i' x (by omega)) fun i' x y => other i' x (by omega)
  have row : ∀ i, w₀ ≤ i → i ≤ n → whole j z a i := fun i wi iN => (le_total i m₀).elim (pre i wi) fun q => (old i q iN).1
  have cold : ∀ i, m₀ ≤ i → i ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 :=
    fun i mi iN => T w₀ i (by omega) (by omega) fun i' x y => row i' x (by omega)
  -- no exit site is retired
  have on (x : Bool) : claim j z (exitSite j x) (date a (n+1)) := by
    by_cases h : P x
    · exact W.stands_on (w₀ := w₀) (by omega) nN row size (R := j.s.Q+3) (by omega) fun u q1 q2 => by
        rcases le_total u m₀ with q|q
        · exact sp x h u (by omega) q
        · exact (old u q (by omega)).2.2 x h
    · exact other n (by omega) (Nat.lt_succ_self n) x h
  have new : whole j z a (n+1) := by
    by_contra bad
    obtain ⟨x,off⟩ := W.breaks late (by omega) nN row size bad
    exact off (on x)
  have st (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) := W.age_walk (k := k) (n := n) (by omega) nN k0 kQ
    (whole.claims (row n (by omega) le_rfl) k0 kQ) (whole.claims new k0 kQ) (cold n (by omega) le_rfl k k0 kQ)
  have now := old n (by omega) le_rfl
  obtain ⟨_,k₁,k10,k1Q,hk⟩ := tall_or_young (W.trunc (show n ≤ N by omega)) (by omega) (fun i mi iN => row i (by omega) iN) cold k0 kQ
    (by omega) (fun i mi iN => no i mi (by omega)) n (by omega) le_rfl
  refine ⟨new,fun k k0 kQ => ?_,fun x px _ h => ?_⟩
  · have := abs_cases (k-k₁)
    have := profile (M := 1403*j.s.Q) (row n (by omega) le_rfl) k10 k1Q hk (j.s.Q-1) k k0 kQ (by omega)
    have := now.2.1 k k0 kQ
    have := st k k0 kQ
    omega
  · obtain ⟨e0,eQ,_,_⟩ := exit_span size x
    have a1 := st _ e0 eQ
    have a2 := now.2.1 _ e0 eQ
    have c' := whole.claims (row n (by omega) le_rfl) e0 eQ
    have h' : j.s.U ≤ rowAge j z a (exitSite j x) n+(j.s.Q+3) := by omega
    have bit := now.2.2 x px c' h'
    by_cases same : j.A.h (pt j z (exitSite j x)) (date a (n+1)) = j.A.h (pt j z (exitSite j x)) (date a n)
    · rw [← bit]; unfold rowBit; rw [same]
    obtain ⟨u,C⟩ := W.call_of (k := exitSite j x) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl c'.1)
    have S := C.spread
    have un := C.lt
    have held := S.2.2.1 n (by omega) (by omega)
    have F := j.physical (atTime j.A.h (date a u)) (pt j z (exitSite j x)) _ C.made
    have m1 : member j.A (pt j z (exitSite j x)) (date a u) := by have := c'.1; unfold member at this ⊢; rwa [held] at this
    have e1 : rowAge j z a (exitSite j x) n = rowAge j z a (exitSite j x) u := by unfold rowAge; rw [held]
    have e2 : rowBit j z a (exitSite j x) n = rowBit j z a (exitSite j x) u := by unfold rowBit; rw [held]
    rcases bit_stays F m1 (on x).1 (R := j.s.Q+3) (by change j.s.Q+3 < 3*j.s.Q; omega) (by rw [e1] at h'; exact h') (by rw [e2] at bit; exact bit) with q|q
    · have : rowAge j z a (exitSite j x) (n+1) = 0 := q
      omega
    · exact q

/-- **So the row is young after `passN`**, and it is whole until then, or an exit site which is not spared is retired before. -/
theorem Window.glides_young (W : Window j z a N) (T : Thaws j z a N) (sites : armSites j z a N) (late : 43*highN j.s ≤ w₀)
    (late' : j.s.Q*(266*highN j.s) ≤ m₀) (wm : w₀+2818*highN j.s ≤ m₀) (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i)
    (band : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m₀ ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3))
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3))
    (size : 1000 ≤ j.s.Q) (P : Bool → Prop) (sp : ∀ x, P x → ∀ i, m₀ ≤ i+highN j.s → i ≤ m₀ → spared j z (exitSite j x) a (j.s.Q+3) i)
    (long : m₀+passN j ≤ N) :
    (∃ i, m₀ ≤ i ∧ i ≤ m₀+passN j ∧ young j z a i ∧ ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') ∨
      ∃ b, m₀ ≤ b ∧ b < m₀+passN j ∧ (∀ i, w₀ ≤ i → i ≤ b → whole j z a i) ∧ (∀ x, P x → spared j z (exitSite j x) a (j.s.Q+3) b) ∧
        ∃ x, ¬P x ∧ ¬claim j z (exitSite j x) (date a (b+1)) := by
  have H := highN_pos j
  have G := W.glides T late wm pre band k0 kQ high size P sp
  have ex : ∃ i, m₀ ≤ i ∧ i ≤ m₀+passN j ∧ (young j z a i ∨ i < m₀+passN j ∧ ∃ x, ¬P x ∧ ¬claim j z (exitSite j x) (date a (i+1))) := by
    by_contra! no
    have row : ∀ i, w₀ ≤ i → i ≤ m₀+passN j → whole j z a i := fun i wi iN => (le_total i m₀).elim (pre i wi) fun q =>
      (G i q (by omega) (fun i' x y => (no i' x (by omega)).1) fun i' x y => (no i' x (by omega)).2 (by omega)).1
    obtain ⟨i,x,y,h⟩ := rolls_high (W.trunc long) (m₀ := m₀) (by omega) late' (fun i mi => row i (by omega))
      (fun i mi iN => T w₀ i (by omega) (by omega) fun i' x y => row i' x (by omega))
      (fun b k kQ => site_trunc (sites b k kQ) long) k0 kQ (by have := (stages j.s).1; omega) le_rfl
    exact (no i x y).1 h
  obtain ⟨x,y,h⟩ := Nat.find_spec ex
  have before := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = i at *
  have upto : ∀ i', m₀ ≤ i' → i' ≤ i → whole j z a i' ∧ _ ∧ ∀ x, P x → spared j z (exitSite j x) a (j.s.Q+3) i' := fun i' q ii =>
    G i' q (by omega) (fun i'' x' y' h' => before i'' (by omega) ⟨x',by omega,.inl h'⟩) fun i'' x' y' q' nq => by
      by_contra off
      exact before i'' (by omega) ⟨x',by omega,.inr ⟨by omega,q',nq,off⟩⟩
  have rows : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i' := fun i' wi ii => (le_total i' m₀).elim (pre i' wi) fun q => (upto i' q ii).1
  rcases h with h|⟨l,h⟩
  · exact .inl ⟨i,x,y,h,rows⟩
  · exact .inr ⟨i,x,l,rows,(upto i x le_rfl).2.2,h⟩

end
end Gacs.Paper.SteadyBirth
