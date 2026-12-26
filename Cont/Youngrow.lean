module

public import Cont.Round
public import Cont.Captured

/-! **A young row is settled two upper dwells later**: whole, low, in one period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n i w₀ : ℕ}

/-- The two forms of a clean site. -/
theorem ext_site {x : ℤ} (S : Site j x a N) : Ext.Site j x a N := ⟨S.fund,S.warm,S.tests⟩

theorem Window.young_fresh (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (wi : w₀+2819*highN j.s ≤ i) (row : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') (y : young j z a i) :
    ∀ n, i ≤ n → n ≤ i+2*highN j.s → n ≤ N → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') ∧ fresh j z a n := by
  have two := two_le j
  have H := highN_pos j
  have B := big_age W.fund
  have rat := ratio j.s
  have Q3 := (stages j.s).1
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  -- the ages of the whole row on the short stretch
  have ages : ∀ n, i ≤ n → n ≤ i+2*highN j.s → n ≤ N → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') →
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ rowAge j z a k i+3 := fun n i1 i2 nN w k k0 kQ =>
    W.slow_by (ext_site (R k k0 kQ)) (by omega) k0 kQ i1 nN (fun i' x _ => whole.claims (w i' (by omega) (by omega)) k0 kQ)
      (fun i' x _ => T w₀ i' (by omega) (by omega) (fun q x' _ => w q x' (by omega)) k k0 kQ) (by omega)
  have rows : ∀ n, i ≤ n → n ≤ i+2*highN j.s → n ≤ N → ∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i' := by
    intro n i1
    induction n, i1 using Nat.le_induction with
    | base => exact fun _ _ => row
    | succ n i1 ih =>
      intro i2 nN
      have w := ih (by omega) (by omega)
      have wn : whole j z a (n+1) := by
        by_contra bad
        obtain ⟨x,off⟩ := W.breaks (w₀ := w₀) late (by omega) nN w (by omega) bad
        obtain ⟨e0,eQ,_,_⟩ := exit_span (j := j) (by omega) x
        obtain ⟨u,C,r,_⟩ := W.broken (w₀ := w₀) (by omega) nN (by omega) e0 eQ w off
        have Sp := C.spread
        have un := C.lt
        have top : rowAge j z a (exitSite j x) u = j.s.U-1 := r.2.1.1
        have e1 : rowAge j z a (exitSite j x) n = rowAge j z a (exitSite j x) u := by
          unfold rowAge; rw [Sp.2.2.1 n (by omega) (by omega)]
        have := ages n i1 (by omega) (by omega) w (exitSite j x) e0 eQ
        have := y.1 (exitSite j x) e0 eQ
        omega
      intro q x x'
      rcases Nat.lt_or_ge n q with h|h
      · rw [show q = n+1 by omega]; exact wn
      · exact w q x h
  intro n i1 i2 nN
  have w := rows n i1 i2 nN
  have g := ages n i1 i2 nN w
  refine ⟨w,w n (by omega) le_rfl,fun k k0 kQ => ?_,?_⟩
  · have := g k k0 kQ
    have := y.1 k k0 kQ
    change rowAge j z a k n+1 < j.s.U
    omega
  · have := g (center j.s) (by omega) (by omega)
    have := y.2
    change 4*rowAge j z a ((j.s.Q/2:ℕ):ℤ) n ≤ 3*j.s.Q
    rw [← ec]
    omega

/-- **The settled low row.** -/
theorem Window.young_settled (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (wi : w₀+2819*highN j.s ≤ i) (row : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') (y : young j z a i) (iN : i+2*highN j.s ≤ N) :
    Nineteen.settled j.r j.h z (date a (i+2*highN j.s)) := fun t tv vt => by
  have F := W.young_fresh T R size late wi row y
  refine fresh_at (a := a) (n := i) (N := i+2*highN j.s) ?_ tv fun m x x' => (F m x x' (by omega)).2
  have e : date a (i+2*highN j.s) = date a i+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  rw [e] at vt
  exact le_of_add_le_add_right vt

end
end Gacs.Paper.SteadyBirth
