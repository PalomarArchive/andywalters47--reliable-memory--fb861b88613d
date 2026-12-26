module

public import Cont.Notsoon
public import Cont.Extinct

/-! **Once the root has left the growth ages, so has the arm.** The row climbs a few Q over `stopAt` (`past_root`); then each arm cell
is less than Q behind (`Ext.lagging`), and with a root that far ahead the arm climbs over `stopAt` too (`Ext.arms_past`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Pending
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m₀ : ℕ}

theorem Window.row_some {g A : ℕ} (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀) (gU : g+A < j.s.U)
    (gQ : j.s.Q < g) (gS : g ≤ stopAt j.s) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N)
    (top : ∀ k : ℕ, k < j.s.Q → g < rowAge j z a k m₀) {k n : ℕ}
    (kQ : k < j.s.Q) (late : m₀+(132*A*highN j.s+1600*(j.s.Q*highN j.s)) ≤ n) (nN : n ≤ N) : g+A ≤ rowAge j z a k n+j.s.Q := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have H := highN_pos j
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have g1 : ∀ k, k < j.s.Q → gap (j.s.Q/2) k ≤ j.s.Q := fun k h => by unfold gap; omega
  have slackle : ∀ A, Kept132.slack j.s.Q A ≤ 2+670*j.s.Q := fun A => by
    unfold Kept132.slack
    have := min_le_right (A-1) j.s.Q
    omega
  have rows : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → g < rowAge j z a k i := fun k kQ i x y =>
    (top k kQ).trans_le (W.row_mono L early (by omega) (by omega) le_rfl x y)
  obtain ⟨F,eF⟩ : ∃ F, F = highN j.s+j.s.Q*(801*highN j.s) := ⟨_,rfl⟩
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ Q3
  have cost : F+(132*A+66*j.s.Q+(2+670*j.s.Q))*highN j.s ≤ 132*A*highN j.s+1600*(j.s.Q*highN j.s) := by
    have e2 : (132*A+66*j.s.Q+(2+670*j.s.Q))*highN j.s = 132*A*highN j.s+736*(j.s.Q*highN j.s)+2*highN j.s := by ring
    have e3 : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
    rw [e2,eF,e3]
    omega
  have R := W.clocked (L.later F) (by omega) (by omega) (fun k kQ i x y => W.row_fresh L early (by omega) (by omega) (by omega) y) sites
  have arms : ∀ b m n, n ≤ N-(m₀+F) → Ext.onAt j (endOf j z b) b a m (m₀+F+n) →
      g-j.s.Q ≤ Ext.ageAt j (endOf j z b) b a m (m₀+F+n) := by
    intro b m n hn on
    have far := (Ext.wing_far on.1).2
    rw [on.2] at far
    have mQ : m ≤ j.s.Q := by exact_mod_cast far
    have mm := Nat.mul_le_mul_right (801*highN j.s) mQ
    have key := Ext.lagging (r := m₀) (g := g) (sites b) (fun i x y _ => by
      have e : Ext.spot j (endOf j z b) b ((0:ℕ):ℤ) = pt j z ((if b then j.s.Q-1 else 0 : ℕ):ℤ) := by
        unfold Ext.spot endOf pt
        cases b
        · simp
        · simp only [ite_true]
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
      unfold Ext.ageAt
      rw [e]
      exact rows (if b then j.s.Q-1 else 0) (by split <;> omega) i x y) gS (by omega) m (m₀+F+n) (by omega) (by omega) on
    omega
  have fin := R.climbs (B0 := g-j.s.Q) (by omega) (by omega) (fun k n kQ nN => by
      have := rows k kQ (m₀+F+n) (by omega) (by omega)
      omega) arms A (by omega) k kQ (n-(m₀+F)) (by
        have : (132*A+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q A)*highN j.s ≤ (132*A+66*j.s.Q+(2+670*j.s.Q))*highN j.s :=
          Nat.mul_le_mul_right _ (by have := g1 k kQ; have := slackle A; omega)
        omega) (by omega)
  rw [show m₀+F+(n-(m₀+F)) = n by omega] at fin
  omega

/-- **The root climbs away from `stopAt`** over a stretch. -/
theorem past_root {o : ℤ} {lo hi : Time} {i n : ℕ} (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (A : armSites j o a N)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (i0 : 2*highN j.s ≤ i)
    (high : stopAt j.s < rowAge j o a ((j.s.Q:ℤ)-1) i) (late : i+3200*(j.s.Q*highN j.s) ≤ n) (nN : n ≤ N) :
    stopAt j.s+8*j.s.Q < rowAge j o a ((j.s.Q:ℤ)-1) n := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have H := highN_pos j
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have L := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have rows : ∀ i, i ≤ N → whole j o a i := fun i y => rows_of_strip b.strip (lo0.trans (date_le.mpr (Nat.zero_le _))) ((date_le.mpr y).trans to₀)
  obtain ⟨r',hr⟩ : ∃ r', r' = highN j.s := ⟨_,rfl⟩
  obtain ⟨m',rfl⟩ : ∃ m', i = r'+m' := ⟨i-r',by omega⟩
  obtain ⟨N',hN⟩ : ∃ N', N = r'+N' := ⟨N-r',by omega⟩
  obtain ⟨n',rfl⟩ : ∃ n', n = r'+n' := ⟨n-r',by omega⟩
  have W : Window j o (a+r') N' := by
    have := window_of_rows C (r := r') (by omega) (by omega) (fun i _ y => rows i y)
    rwa [show N-r' = N' by omega] at this
  have es (k : ℤ) (i : ℕ) : rowAge j o (a+r') k i = rowAge j o a k (r'+i) := by unfold rowAge; rw [date_shift]
  have L' := lined_of_strip b.strip (a := a+r') (r := m') (N := N') (by rw [date_shift]; exact from₀.trans (date_le.mpr (Nat.zero_le _)))
    (by rw [date_shift,← hN]; exact to₀)
  have e1 : 132*(12*j.s.Q)*highN j.s = 1584*(j.s.Q*highN j.s) := by ring
  have fin := W.row_some (g := stopAt j.s-j.s.Q) (A := 12*j.s.Q) L'.1 (by omega) (by omega) (by omega) (by omega) big
    (fun b k kQ => site_trunc (A.shift (r := r') (by omega) b k kQ) (by omega)) (fun k kQ => ?_) (k := j.s.Q-1) (n := n') (by omega) (by rw [e1]; omega) (by omega)
  · rw [es,Nat.cast_sub (by omega),Nat.cast_one] at fin
    omega
  · have low := L.2 (r'+m') (by omega) (by omega)
    have w := rows (r'+m') (by omega)
    rw [es]
    have := w.spread low (j.s.Q-1) (by omega) (j.s.Q-1-k) (by omega)
    rw [show ((j.s.Q-1:ℕ):ℤ)-((j.s.Q-1-k:ℕ):ℤ) = k by omega,show ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1 by omega] at this
    omega

namespace Ext
/-- **The arm follows its root over `stopAt`.** -/
theorem arms_past {o : ℤ} {D : Bool} {r m n : ℕ} (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (big : 200000000000000*j.s.Q ≤ j.s.U)
    (high : ∀ n, r ≤ n → n ≤ N → rootAt j o D a n → stopAt j.s+8*j.s.Q < ageAt j o D a 0 n)
    (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) (r1 : r+1680*(j.s.Q*highN j.s) ≤ n) (r2 : n ≤ r+1800*(j.s.Q*highN j.s)) (nN : n ≤ N) (on : onAt j o D a m n) :
    stopAt j.s < ageAt j o D a m n := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have H := highN_pos j
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ Q3
  obtain ⟨s,hs⟩ : ∃ s, s = r+801*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  obtain ⟨n',rfl⟩ : ∃ n', n = s+n' := ⟨n-s,by omega⟩
  have es (m i : ℕ) : ageAt j o D (a+s) m i = ageAt j o D a m (s+i) := by unfold ageAt; rw [date_shift]
  have eo (m i : ℕ) : onAt j o D (a+s) m i ↔ onAt j o D a m (s+i) := by unfold onAt; rw [date_shift]
  have er (i : ℕ) : rootAt j o D (a+s) i ↔ rootAt j o D a (s+i) := by unfold rootAt; rw [date_shift]
  have sites' : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) (a+s) n' := fun k kQ => site_trunc ((sites k kQ).shift (r := s) (by omega)) (by omega)
  have fin := climbs_from (B0 := stopAt j.s+1-j.s.Q) sites' (fun m i iN h => ?_) (fun A i AU d iN rt => ?_) j.s.Q (by omega) m m1 mQ n' ?_ le_rfl ((eo m n').mpr on)
  · rw [es] at fin; omega
  · rw [eo] at h
    rw [es]
    have far := (wing_far h.1).2
    rw [h.2] at far
    have mQ : m ≤ j.s.Q := by exact_mod_cast far
    have mm := Nat.mul_le_mul_right (801*highN j.s) mQ
    have e3 : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
    have := lagging (r := r) (g := stopAt j.s) sites (fun n x y rt => (Nat.le_add_right _ _).trans_lt (high n x y rt)) le_rfl (by omega) m (s+i) (by omega) (by omega) h
    omega
  · rw [er] at rt
    rw [es]
    have h := high (s+i) (by omega) (by omega) rt
    have h1 : (132*A)*highN j.s ≤ due j.s.Q A 0*highN j.s := Nat.mul_le_mul_right _ (by unfold due; omega)
    have h2 : A ≤ 8*j.s.Q := by
      by_contra! c
      have : (132*(8*j.s.Q))*highN j.s ≤ 132*A*highN j.s := Nat.mul_le_mul_right _ (by omega)
      have e : (132*(8*j.s.Q))*highN j.s = 1056*(j.s.Q*highN j.s) := by ring
      omega
    omega
  · have h : due j.s.Q j.s.Q m ≤ 868*j.s.Q+2 := by unfold due; omega
    have := Nat.mul_le_mul_right (highN j.s) h
    have e : (868*j.s.Q+2)*highN j.s = 868*(j.s.Q*highN j.s)+2*highN j.s := by ring
    omega
end Ext

end
end Gacs.Paper.SteadyBirth
