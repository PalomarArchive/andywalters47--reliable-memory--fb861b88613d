module

public import Cont.Youngrow
public import Cont.Highpass
public import Cont.Captured
public import Cont.Round

/-! **A whole row on its way to the turn.** Away from the turn the centre has the highest age of the row, the ages do not go down, and the
row does not break. So a row which is young at the date i was young before, or it was seen in the last ages of its period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i w₀ : ℕ}

/-- **Away from the turn the centre is the oldest.** -/
theorem top_center (w : whole j z a n) (no : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n+1 < j.s.U) :
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n := by
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have key (D : ℕ) : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → |k-center j.s| ≤ D → rowAge j z a k n ≤ rowAge j z a (center j.s) n := by
    induction D with
    | zero =>
      intro k _ _ h
      have := abs_cases (k-center j.s)
      have e : k = center j.s := by omega
      rw [e]
    | succ D ih =>
      intro k k0 kQ h
      have ha := abs_cases (k-center j.s)
      rcases lt_trichotomy k (center j.s) with c|c|c
      · have pr := (pair_ages (w k (by omega) (by omega))).1 c
        have h1 := abs_cases (k+1-center j.s)
        have i1 := ih (k+1) (by omega) (by omega) (by omega)
        have := no k k0 kQ
        unfold stepIn at pr
        omega
      · rw [c]
      · have pr := (pair_ages (w (k-1) (by omega) (by omega))).2 (by omega)
        rw [sub_add_cancel] at pr
        have h1 := abs_cases (k-1-center j.s)
        have i1 := ih (k-1) (by omega) (by omega) (by omega)
        have := no k k0 kQ
        unfold stepIn at pr
        omega
  intro k k0 kQ
  exact key (|k-center j.s|).toNat k k0 kQ (by have := abs_nonneg (k-center j.s); omega)

/-- **One date of a whole row away from the turn.** -/
theorem Window.onward (W : Window j z a N) (T : Thaws j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (wn : w₀+2819*highN j.s ≤ n) (nN : n+1 ≤ N)
    (row : ∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') (top : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n)
    (low : rowAge j z a (center j.s) n+3 < j.s.U) :
    whole j z a (n+1) ∧ (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a k (n+1) ∧ rowAge j z a k (n+1) ≤ rowAge j z a k n+1) ∧
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k (n+1) ≤ rowAge j z a (center j.s) (n+1) := by
  have H := highN_pos j
  have wh : whole j z a (n+1) := by
    by_contra bad
    obtain ⟨k,k0,kQ,_⟩ := W.break_high late wn nN row size bad
    have := top k k0 kQ
    omega
  have st : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a k (n+1) ∧ rowAge j z a k (n+1) ≤ rowAge j z a k n+1 := fun k k0 kQ => by
    have := top k k0 kQ
    rcases W.age_walk (by omega) nN k0 kQ ((row n (by omega) le_rfl).claims k0 kQ) (wh.claims k0 kQ)
      (T w₀ n (by omega) (by omega) row k k0 kQ) with h|h|h <;> omega
  refine ⟨wh,st,top_center wh fun k k0 kQ => ?_⟩
  have := st k k0 kQ
  have := top k k0 kQ
  omega

/-- **A whole row keeps standing** while its centre is away from the turn. -/
theorem Window.stays (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (wi : w₀+2819*highN j.s ≤ i) (row : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') {r : ℕ}
    (top : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ rowAge j z a (center j.s) i) (low : rowAge j z a (center j.s) i+r+3 < j.s.U) :
    ∀ n, i ≤ n → n ≤ i+r*lowN j.s → n ≤ N → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') ∧
      (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n) ∧
      rowAge j z a (center j.s) i ≤ rowAge j z a (center j.s) n ∧ rowAge j z a (center j.s) n ≤ rowAge j z a (center j.s) i+r := by
  have two := two_le j
  have H := highN_pos j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  intro n i1
  induction n, i1 using Nat.le_induction with
  | base => exact fun _ _ => ⟨row,top,le_rfl,Nat.le_add_right _ _⟩
  | succ n i1 ih =>
    intro i2 nN
    obtain ⟨w,t,l,u⟩ := ih (by omega) (by omega)
    obtain ⟨wh,st,t'⟩ := W.onward T size late (by omega) nN w t (by omega)
    have w' : ∀ i', w₀ ≤ i' → i' ≤ n+1 → whole j z a i' := fun i' x y => by
      rcases Nat.lt_or_ge n i' with h|h
      · rwa [show i' = n+1 by omega]
      · exact w i' x h
    refine ⟨w',t',l.trans (st _ c0 cQ).1,?_⟩
    exact W.slow_by (ext_site (R _ c0 cQ)) (by omega) c0 cQ (by omega) nN (fun i' x y => (w' i' (by omega) y).claims c0 cQ)
      (fun i' x y => T w₀ i' (by omega) (by omega) (fun q x' y' => w' q x' (by omega)) _ c0 cQ) i2

/-- **A young row was young, or it was seen in the last ages.** -/
theorem Window.meets_top (W : Window j z a N) (T : Thaws j z a N) (late : 43*highN j.s ≤ w₀) (wm : w₀+2819*highN j.s ≤ m)
    (row : ∀ i', w₀ ≤ i' → i' ≤ m → whole j z a i') (Q8 : 1000 ≤ j.s.Q) (far : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m+j.s.Q < j.s.U)
    (mi : m ≤ i) (iN : i ≤ N) (y : young j z a i) :
    young j z a m ∨ ∃ n, m ≤ n ∧ n ≤ i ∧ (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') ∧
      (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n) ∧
      j.s.U ≤ rowAge j z a (center j.s) n+j.s.Q/2 ∧ rowAge j z a (center j.s) n+j.s.Q/2 ≤ j.s.U := by
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  by_contra! no
  obtain ⟨ny,no⟩ := no
  have key : ∀ n, m ≤ n → n ≤ i → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') ∧
      (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n) ∧
      rowAge j z a (center j.s) n+j.s.Q/2 < j.s.U ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m ≤ rowAge j z a k n := by
    intro n mn
    induction n, mn using Nat.le_induction with
    | base =>
      exact fun _ => ⟨row,top_center (row m (by omega) le_rfl) fun k k0 kQ => by have := far k k0 kQ; omega,
        by have := far _ c0 cQ; omega,fun _ _ _ => le_rfl⟩
    | succ n mn ih =>
      intro ni
      obtain ⟨w,t,l,g⟩ := ih (by omega)
      obtain ⟨wh,st,t'⟩ := W.onward T (by omega) late (by omega) (by omega) w t (by omega)
      have w' : ∀ i', w₀ ≤ i' → i' ≤ n+1 → whole j z a i' := fun i' x y => by
        rcases Nat.lt_or_ge n i' with h|h
        · rwa [show i' = n+1 by omega]
        · exact w i' x h
      refine ⟨w',t',?_,fun k k0 kQ => (g k k0 kQ).trans (st k k0 kQ).1⟩
      by_contra! c
      have := no (n+1) (by omega) ni w' t' c
      have := (st _ c0 cQ).2
      omega
  obtain ⟨_,_,_,g⟩ := key i mi le_rfl
  exact ny ⟨fun k k0 kQ => (g k k0 kQ).trans (y.1 k k0 kQ),by have := g _ c0 cQ; have := y.2; omega⟩

/-- The members of a whole row away from the turn. -/
theorem members_low (w : whole j z a n) (no : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n+1 < j.s.U) : members j.r j.h z (date a n) := by
  have c := w.cohort
  refine ⟨c.1,⟨c.1.1,fun i l => ?_⟩,c.2⟩
  have l' : i+1 < j.s.Q := l
  exact common_of (c.1.1.2 i l) (no i (by omega) (by omega)) (no ((i+1:ℕ):ℤ) (by omega) (by omega))

/-- **A turn which is seen is captured.** A whole row in the last ages at the date n, and a young row at the date i: there is a capture
between. -/
theorem Window.turn_seen (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (wide : 160000000000000000 ≤ j.s.Q)
    (big : 200000000000000*j.s.Q ≤ j.s.U)
    {v₀ : ℕ} (late : 43*highN j.s ≤ w₀) (wn : w₀+2819*highN j.s ≤ n) (rowN : ∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i')
    (top : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a (center j.s) n)
    (h1 : j.s.U ≤ rowAge j z a (center j.s) n+j.s.Q/2) (h2 : rowAge j z a (center j.s) n+j.s.Q/2 ≤ j.s.U) (ni : n ≤ i)
    (late' : 43*highN j.s ≤ v₀) (vi : v₀+2819*highN j.s ≤ i) (rowI : ∀ i', v₀ ≤ i' → i' ≤ i → whole j z a i') (y : young j z a i)
    (room : i+2*(j.s.Q*highN j.s) ≤ N) (span : i+2*(j.s.Q*highN j.s) ≤ n+highN j.s.next)
    (sound : ∀ i ≤ N, unhurt j.s j.L j.h z (date a i)) :
    ∃ c, date a n ≤ c ∧ c ≤ date a N ∧ captures j.r j.h z c := by
  have two := two_le j
  have H := highN_pos j
  have rat := ratio j.s
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  have tests : ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N → guard j.A.M j.A.h (pt j z 0) v true := fun v l h =>
    (W.tests 0 (by omega) (by omega) v l h).2
  -- the old row in the last ages
  have S := W.stays T R (by omega) late wn rowN (r := 3) top (by omega)
  obtain ⟨u,u1,u2,cu⟩ := whole_candidate (n₁ := n) (n₂ := n+highN j.s) (by omega) le_rfl tests
    (fun m x y => (S m x (by omega) (by omega)).1 m (by omega) le_rfl) fun i _ y => sound i (by omega)
  obtain ⟨wu,tu,lu,hu⟩ := S u u1 (by omega) (by omega)
  have mu : members j.r j.h z (date a u) := members_low (wu u (by omega) le_rfl) fun k k0 kQ => by have := tu k k0 kQ; omega
  have gate : Nineteen.anchor j.r j.h z (date a u) := .inr ⟨mu,by
    change 4*j.s.U ≤ 4*rowAge j z a ((j.s.Q/2:ℕ):ℤ) u+3*j.s.Q
    rw [← ec]
    omega⟩
  -- the new row
  have y2 := y.2
  have ti := top_center (rowI i (by omega) le_rfl) fun k k0 kQ => by have := y.1 k k0 kQ; omega
  have S' := W.stays T R (by omega) late' vi rowI (r := 1000000000000) ti (by omega)
  have sd : settleDwells j.s = 900000000000 := by unfold settleDwells; omega
  have fr : ∀ m, i ≤ m → m ≤ i+900000000001*highN j.s → fresh j z a m := fun m x y => by
    obtain ⟨w,t,_,h⟩ := S' m x (by omega) (by omega)
    refine ⟨w m (by omega) le_rfl,fun k k0 kQ => ?_,?_⟩
    · have := t k k0 kQ
      change rowAge j z a k m+1 < j.s.U
      omega
    · change 4*rowAge j z a ((j.s.Q/2:ℕ):ℤ) m ≤ 3*j.s.Q
      rw [← ec]
      omega
  obtain ⟨v,v1,v2,cv⟩ := whole_candidate (n₁ := i+900000000000*highN j.s) (n₂ := i+900000000001*highN j.s) (by omega) (by omega) tests
    (fun m x y => (fr m (by omega) y).row) fun i _ y => sound i (by omega)
  have pat : patient j.r j.h z (date a v) := by
    intro t tv near'
    refine fresh_at (n := i) (N := v) ?_ tv fun m x y => fr m x (by omega)
    have e : date a i+settleSpan j.s ≤ date a v := by
      have : settleSpan j.s = ((900000000000*highN j.s:ℕ):Time) := by
        unfold settleSpan
        rw [sd]
        push_cast
        rw [high_cast]
      rw [this,←date_add]
      exact date_le.mpr v1
    exact le_of_add_le_add_right (e.trans near')
  obtain ⟨c,c1,c2,cap,_⟩ := first_packet j.gridline cu gate (date_le.mpr (by omega)) (by
    rw [← high_cast,← date_add]
    exact date_le.mpr (show v ≤ u+highN j.s.next by omega)) cv pat
  exact ⟨c,(date_le.mpr u1).trans c1,c2.trans (date_le.mpr (by omega)),cap⟩

end
end Gacs.Paper.SteadyBirth
