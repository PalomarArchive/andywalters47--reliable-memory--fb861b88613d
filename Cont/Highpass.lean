module

public import Cont.Shortopen
public import Cont.Lowarm

/-! **A whole row passes the high ages within one period.** A row which is whole for a while with no pitch near the turn stays whole and
climbs. At the first date with a pitch 10⁹·Q ages before the turn all pitches are near that age, and it takes long until the first of
them comes to the turn. So the row shows high ages only for 1000·Q upper dwells. This holds for every start, also after damage. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {m₀ T M w₀ : ℕ} {lo : Time}

/-- **The profile away from the turn** is flat: neighbours differ by at most one age. -/
theorem profile_flat {i : ℕ} (w : whole j z a i) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (low : j.s.Q < rowAge j z a k i)
    (high : rowAge j z a k i+j.s.Q < j.s.U) (D : ℕ) (DQ : D ≤ j.s.Q) :
    ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → |k'-k| ≤ D → rowAge j z a k' i ≤ rowAge j z a k i+D ∧ rowAge j z a k i ≤ rowAge j z a k' i+D := by
  have two := two_le j
  induction D with
  | zero =>
    intro k' _ _ h
    have := abs_cases (k'-k)
    have e : k' = k := by omega
    subst e
    omega
  | succ D ih =>
    intro k' k0' kQ' h
    have ih := ih (by omega)
    have := abs_cases (k'-k)
    rcases le_or_gt |k'-k| (D:ℤ) with q|q
    · have := ih k' k0' kQ' q
      omega
    rcases lt_or_ge k k' with r|r
    · have pr := pair_ages (w (k'-1) (by omega) (by omega))
      rw [sub_add_cancel] at pr
      have h1 := abs_cases (k'-1-k)
      have i1 := ih (k'-1) (by omega) (by omega) (by omega)
      have t1 := age_top j z a (k'-1) i
      have t2 := age_top j z a k' i
      unfold stepIn at pr
      rcases lt_or_ge (k'-1) (center j.s) with c|c
      · have := pr.1 c; omega
      · have := pr.2 c; omega
    · have pr := pair_ages (w k' (by omega) (by omega))
      have h1 := abs_cases (k'+1-k)
      have i1 := ih (k'+1) (by omega) (by omega) (by omega)
      have t1 := age_top j z a (k'+1) i
      have t2 := age_top j z a k' i
      unfold stepIn at pr
      rcases lt_or_ge k' (center j.s) with c|c
      · have := pr.1 c; omega
      · have := pr.2 c; omega

/-- **A whole row breaks only at the turn.** -/
theorem Window.break_high {b : ℕ} (W : Window j z a N) (late : 43*highN j.s ≤ w₀)
    (w0 : w₀+2819*highN j.s ≤ b) (bN : b+1 ≤ N) (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) (size : 1000 ≤ j.s.Q) (bad : ¬whole j z a (b+1)) :
    ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k b+3 := by
  have H := highN_pos j
  obtain ⟨x,off⟩ := W.breaks late (by omega) bN row size bad
  obtain ⟨e0,eQ,_,_⟩ := exit_span size x
  obtain ⟨u,C,r,_⟩ := W.broken (by omega) bN (by omega : w₀+highN j.s ≤ b+1) e0 eQ row off
  have Sp := C.spread
  have un := C.lt
  have top : rowAge j z a (exitSite j x) u = j.s.U-1 := r.2.1.1
  have : rowAge j z a (exitSite j x) b = rowAge j z a (exitSite j x) u := by unfold rowAge; rw [Sp.2.2.1 b (by omega) (by omega)]
  exact ⟨_,e0,eQ,by omega⟩

/-- The time of the climb. -/
def climbN (j : Stage p d) : ℕ := (132*(j.s.U-1000000000*j.s.Q)+1550*j.s.Q+1300)*highN j.s

/-- **From a whole row with no pitch near the turn on, there are high ages only for a long time, within one climb.** -/
theorem Window.passes_high (W : Window j z a N) (T : Thaws j z a N) (sites : armSites j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q)
    (late : 43*highN j.s ≤ w₀) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (row : ∀ i, w₀ ≤ i → i ≤ w₀+2819*highN j.s → whole j z a i)
    (low : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k (w₀+2819*highN j.s)+1000000000*j.s.Q < j.s.U)
    (room : w₀+2819*highN j.s+climbN j+1000*(j.s.Q*highN j.s) ≤ N) :
    ∃ c, w₀+2819*highN j.s ≤ c ∧ c ≤ w₀+2819*highN j.s+climbN j ∧ ∀ i, c ≤ i → i ≤ c+1000*(j.s.Q*highN j.s) →
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.U ≤ rowAge j z a k i+2000000000*j.s.Q := by
  have H := highN_pos j
  have two := (stages j.s).1
  have rat := ratio j.s
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = w₀+2819*highN j.s := ⟨_,rfl⟩
  rw [← hm] at row low room ⊢
  have cold (e : ℕ) (rows : ∀ i, w₀ ≤ i → i ≤ e → whole j z a i) (eN : e ≤ N) : ∀ i, m₀ ≤ i → i ≤ e → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
      (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 := fun i x y =>
    T w₀ i (by omega) (by omega) fun i' x' y' => rows i' x' (by omega)
  -- the first date at which the row is not whole and low
  have ex : ∃ i, m₀ ≤ i ∧ i ≤ m₀+climbN j ∧ ¬(whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1000000000*j.s.Q < j.s.U) := by
    by_contra! all
    have rows : ∀ i, w₀ ≤ i → i ≤ m₀+climbN j → whole j z a i := fun i x y => by
      rcases Nat.le_total i m₀ with q|q
      · exact row i x q
      · exact (all i q y).1
    have L : Lined j z a m₀ (m₀+climbN j) := ⟨fun i x y k k0 kQ => ⟨whole.claims (all i x y).1 k0 kQ,cold _ rows (by omega) i x y k k0 kQ,.inr (by
        have := (all i x y).2 k k0 kQ
        unfold rowAge at this
        omega)⟩,fun i x y => .inr fun k k0 kQ => by have := (all i x y).2 k k0 kQ; omega⟩
    have := (W.trunc (N' := m₀+climbN j) (by omega)).row_climbs L (by omega) (fun b k kQ => site_trunc (sites b k kQ) (by omega))
      (A := j.s.U-1000000000*j.s.Q-1) (k := 0) (n := m₀+climbN j) (by omega) (by omega) (by
        unfold climbN
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) le_rfl
    have := (all (m₀+climbN j) (by omega) le_rfl).2 0 le_rfl (by omega)
    rw [Nat.cast_zero] at *
    omega
  obtain ⟨x,y,h⟩ := Nat.find_spec ex
  have before := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = c at *
  have mc : m₀ < c := by
    by_contra! q
    obtain rfl : c = m₀ := by omega
    exact h ⟨row c (by omega) le_rfl,low⟩
  obtain ⟨b,rfl⟩ : ∃ b, c = b+1 := ⟨c-1,by omega⟩
  have pre : ∀ i, m₀ ≤ i → i ≤ b → whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1000000000*j.s.Q < j.s.U := fun i wi iN => by
    by_contra q
    exact before i (by omega) ⟨wi,by omega,q⟩
  have rows : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i := fun i x y => by
    rcases Nat.le_total i m₀ with q|q
    · exact row i x q
    · exact (pre i q y).1
  have wb : whole j z a (b+1) := by
    by_contra bad
    obtain ⟨_,c0,cQ,_⟩ := W.break_high late (by omega) (by omega) rows size bad
    have := (pre b (by omega) le_rfl).2 _ c0 cQ
    omega
  have rows' : ∀ i, w₀ ≤ i → i ≤ b+1 → whole j z a i := fun i x y => by
    rcases Nat.lt_or_ge b i with q|q
    · rwa [show i = b+1 by omega]
    · exact rows i x q
  obtain ⟨k,k0,kQ,hk⟩ : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k (b+1)+1000000000*j.s.Q := by
    by_contra! no
    exact h ⟨wb,no⟩
  have st := W.age_walk (k := k) (n := b) (by omega) (by omega) k0 kQ (whole.claims (rows b (by omega) le_rfl) k0 kQ) (whole.claims wb k0 kQ)
    (cold (b+1) rows' (by omega) b (by omega) (by omega) k k0 kQ)
  have lb := (pre b (by omega) le_rfl).2 k k0 kQ
  -- all pitches are near this age
  have flat : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → rowAge j z a k' (b+1)+999999999*j.s.Q ≤ j.s.U ∧ j.s.U ≤ rowAge j z a k' (b+1)+1000000001*j.s.Q :=
    fun k' k0' kQ' => by
      have ab := abs_cases (k'-k)
      have := profile_flat wb k0 kQ (by omega) (by omega) j.s.Q le_rfl k' k0' kQ' (by omega)
      omega
  -- and they stay whole for a while
  have up (e : ℕ) (e1 : b+1 ≤ e) (e2 : e ≤ b+1+1000*(j.s.Q*highN j.s)) (all : ∀ i, w₀ ≤ i → i ≤ e → whole j z a i) (k' : ℤ) (k0' : 0 ≤ k') (kQ' : k' < j.s.Q) :
      rowAge j z a k' e+999998999*j.s.Q ≤ j.s.U+1000*j.s.Q := by
    have g := W.slow_by (m := b+1) (n := e) (r := 1010*j.s.Q) (ext_site (R k' k0' kQ')) (by omega) k0' kQ' e1 (by omega)
      (fun i' x y => whole.claims (all i' (by omega) y) k0' kQ') (fun i' x y => cold e all (by omega) i' (by omega) y k' k0' kQ') (by
        have h1 := Nat.mul_le_mul_left (1010*j.s.Q) (show highN j.s*402 ≤ lowN j.s*403 by omega)
        have h2 : 1010*j.s.Q*(highN j.s*402) = 406020*(j.s.Q*highN j.s) := by ring
        have h3 : 1010*j.s.Q*(lowN j.s*403) = 403*(1010*j.s.Q*lowN j.s) := by ring
        omega)
    have := (flat k' k0' kQ').1
    omega
  have stay : ∀ i, w₀ ≤ i → i ≤ b+1+1000*(j.s.Q*highN j.s) → whole j z a i := by
    by_contra! bad
    have ex : ∃ i, w₀ ≤ i ∧ i ≤ b+1+1000*(j.s.Q*highN j.s) ∧ ¬whole j z a i := bad
    obtain ⟨x',y',h'⟩ := Nat.find_spec ex
    have before := fun i h => Nat.find_min ex (m := i) h
    generalize Nat.find ex = c' at *
    have : b+1 < c' := by
      by_contra! q
      exact h' (rows' c' x' q)
    obtain ⟨b',rfl⟩ : ∃ b', c' = b'+1 := ⟨c'-1,by omega⟩
    have all : ∀ i, w₀ ≤ i → i ≤ b' → whole j z a i := fun i wi iN => by
      by_contra q
      exact before i (by omega) ⟨wi,by omega,q⟩
    obtain ⟨_,c0,cQ,_⟩ := W.break_high late (by omega) (by omega) all size h'
    have := up b' (by omega) (by omega) all _ c0 cQ
    omega
  refine ⟨b+1,by omega,y,fun i i1 i2 k' k0' kQ' => ?_⟩
  suffices rowAge j z a k' (b+1) ≤ rowAge j z a k' i by
    have := (flat k' k0' kQ').2
    omega
  induction i, i1 using Nat.le_induction with
  | base => exact le_rfl
  | succ i i1 ih =>
    have := ih (by omega)
    have st := W.age_walk (k := k') (n := i) (by omega) (by omega) k0' kQ' (whole.claims (stay i (by omega) (by omega)) k0' kQ')
      (whole.claims (stay (i+1) (by omega) i2) k0' kQ') (cold _ stay (by omega) i (by omega) (by omega) k' k0' kQ')
    have := up i i1 (by omega) (fun i' x' y' => stay i' x' (by omega)) k' k0' kQ'
    omega

end
end Gacs.Paper.SteadyBirth
