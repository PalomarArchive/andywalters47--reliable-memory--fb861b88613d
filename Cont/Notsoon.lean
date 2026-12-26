module

public import Cont.Latefall
public import Cont.Endroot
public import Cont.Stagelaw
public import Cont.Beyond

/-! **The sender's end cell does not reach the growth ages early.** A row above an age g is at its last age after a time which depends on
the ages left only (`Window.row_climbs_from`). On a stretch no cell is at its last age, so the end cell is at most at `growAt` until
`earlyN` dates before the end of the stretch (`Stretch.not_soon`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m₀ : ℕ}

/-- **A row above the age g is at its last age after the ages left.** As `row_climbs_late`. -/
theorem Window.row_climbs_from {g G : ℕ} (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀) (gU : g < j.s.U) (gG : j.s.U ≤ g+G*j.s.Q)
    (gQ : j.s.Q < g) (gS : g ≤ stopAt j.s) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N)
    (top : ∀ k : ℕ, k < j.s.Q → g < rowAge j z a k m₀) {k n : ℕ}
    (kQ : k < j.s.Q) (late : m₀+(132*G+2000)*(j.s.Q*highN j.s) ≤ n) (nN : n ≤ N) : j.s.U-1 ≤ rowAge j z a k n := by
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
  obtain ⟨Y,eY⟩ : ∃ Y, Y = G*j.s.Q := ⟨_,rfl⟩
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ Q3
  have cost : F+(132*(Y+j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s ≤ (132*G+2000)*(j.s.Q*highN j.s) := by
    have e1 : (132*G+2000)*(j.s.Q*highN j.s) = 132*(Y*highN j.s)+2000*(j.s.Q*highN j.s) := by rw [eY]; ring
    have e2 : (132*(Y+j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s = 132*(Y*highN j.s)+868*(j.s.Q*highN j.s)+2*highN j.s := by ring
    have e3 : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
    rw [e1,e2,eF,e3]
    omega
  rw [← eY] at gG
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
      omega) arms (j.s.U-1-(g-j.s.Q)) (by omega) k kQ (n-(m₀+F)) (by
        have : (132*(j.s.U-1-(g-j.s.Q))+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q (j.s.U-1-(g-j.s.Q)))*highN j.s ≤
            (132*(Y+j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s :=
          Nat.mul_le_mul_right _ (by have := g1 k kQ; have := slackle (j.s.U-1-(g-j.s.Q)); omega)
        omega) (by omega)
  rw [show m₀+F+(n-(m₀+F)) = n by omega] at fin
  omega

/-- The ages of a whole row away from the last age differ by the distance at most. -/
theorem whole.spread (w : whole j z a m₀) (low : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m₀+1 < j.s.U) (e : ℕ) (eQ : e < j.s.Q) :
    ∀ D : ℕ, D ≤ e → rowAge j z a e m₀ ≤ rowAge j z a ((e:ℤ)-D) m₀+D := by
  intro D
  induction D with
  | zero => intro _; simp
  | succ D ih =>
    intro h
    have i := ih (by omega)
    have pr := pair_ages (w ((e:ℤ)-(D+1:ℕ)) (by omega) (by omega))
    have l1 := low ((e:ℤ)-(D+1:ℕ)) (by omega) (by omega)
    have l2 := low ((e:ℤ)-D) (by omega) (by omega)
    rw [show (e:ℤ)-(D+1:ℕ)+1 = (e:ℤ)-D by push_cast; ring] at pr
    rcases lt_or_ge ((e:ℤ)-(D+1:ℕ)) (center j.s) with q|q
    · have := pr.1 q
      unfold stepIn at this
      omega
    · have := pr.2 q
      unfold stepIn at this
      omega

/-- As `whole.spread`, to the other side. -/
theorem whole.spread_up (w : whole j z a m₀) (low : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m₀+1 < j.s.U) (e : ℕ) :
    ∀ D : ℕ, e+D < j.s.Q → rowAge j z a e m₀ ≤ rowAge j z a ((e:ℤ)+D) m₀+D := by
  intro D
  induction D with
  | zero => intro _; simp
  | succ D ih =>
    intro h
    have i := ih (by omega)
    have pr := pair_ages (w ((e:ℤ)+D) (by omega) (by omega))
    have l1 := low ((e:ℤ)+D) (by omega) (by omega)
    have l2 := low ((e:ℤ)+D+1) (by omega) (by omega)
    rw [show (e:ℤ)+(D+1:ℕ) = (e:ℤ)+D+1 by push_cast; ring]
    rcases lt_or_ge ((e:ℤ)+D) (center j.s) with q|q
    · have := pr.1 q
      unfold stepIn at this
      omega
    · have := pr.2 q
      unfold stepIn at this
      omega

/-- The dates from an age above `growAt` to the last age. -/
def earlyN (j : Stage p d) : ℕ := (132*13200000001+2000)*(j.s.Q*highN j.s)

/-- **The end cell of the sender is at most at `growAt`** until `earlyN` dates before the end of the stretch. -/
theorem not_soon {o : ℤ} {lo hi : Time} {r n : ℕ} (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (A : armSites j o a N)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (r1 : lo+2818*j.s.high ≤ date a r) (r2 : date a r ≤ lo+2820*j.s.high)
    (to₀ : date a N ≤ hi) (long : n+earlyN j ≤ N) {i : ℕ} (iQ : i < j.s.Q) (rN : r+2*highN j.s ≤ N) :
    ∀ q, lo ≤ q → q ≤ date a n → heightAt j o i q ≤ growAt j.s := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have eG : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
  have L := lined_of_strip b.strip r1 to₀
  have rows : ∀ i, r ≤ i → i ≤ N → whole j o a i := fun i x y =>
    rows_of_strip b.strip (le_self_add.trans (r1.trans (date_le.mpr x))) ((date_le.mpr y).trans to₀)
  intro q lq qn
  have H := highN_pos j
  have ex : earlyN j = (132*13200000001+2000)*(j.s.Q*highN j.s) := rfl
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ Q3
  rcases le_total q (date a (r+2*highN j.s)) with c|c
  · have s := b.small iQ
    have st := (stages j.s).2
    have c2 : date a (r+2*highN j.s) ≤ lo+2822*j.s.high := by
      rw [date_add]
      push_cast
      rw [high_cast]
      refine (add_le_add_left r2 _).trans (le_of_eq ?_)
      ring
    have dr := b.drift (k := 2822) iQ le_rfl lq ((date_le.mpr (by omega)).trans to₀ |> qn.trans) (by push_cast; exact c.trans c2)
    omega
  obtain ⟨m,m1,m2,_,e⟩ := at_floor (j := j) c
  have mn : m ≤ n := date_le.mp (m2.trans qn)
  by_contra! high
  have same : heightAt j o i q = rowAge j o a i m := by
    change ((j.A.F (j.A.h (pt j o i) q)).age.val) = _
    unfold rowAge
    rw [show j.A.h (pt j o i) q = j.A.h (pt j o i) (date a m) from e _]
  rw [same] at high
  obtain ⟨r',hr⟩ : ∃ r', r' = r+highN j.s := ⟨_,rfl⟩
  obtain ⟨m',rfl⟩ : ∃ m', m = r'+m' := ⟨m-r',by omega⟩
  obtain ⟨N',hN⟩ : ∃ N', N = r'+N' := ⟨N-r',by omega⟩
  have W : Window j o (a+r') N' := by
    have := window_of_rows C (r := r') (by omega) (by omega) (fun i x y => rows i (by omega) y)
    rwa [show N-r' = N' by omega] at this
  have es (k : ℤ) (i : ℕ) : rowAge j o (a+r') k i = rowAge j o a k (r'+i) := by unfold rowAge; rw [date_shift]
  have L' := lined_of_strip b.strip (a := a+r') (r := m') (N := N') (by rw [date_shift]; exact r1.trans (date_le.mpr (by omega)))
    (by rw [date_shift,← hN]; exact to₀)
  have fin := W.row_climbs_from (g := growAt j.s-j.s.Q) (G := 13200000001) L'.1 (by omega) (by omega) (by omega) (by omega)
    (by rw [show stopAt j.s = j.s.U-10200000000*j.s.Q from rfl]; omega) big (fun b k kQ => site_trunc (A.shift (r := r') (by omega) b k kQ) (by omega))
    (fun k kQ => ?_) (k := 0) (n := N') (by omega) (by omega) le_rfl
  · have := L'.2 N' (by omega) le_rfl 0 le_rfl (by omega)
    rw [Nat.cast_zero] at fin
    omega
  · have low := L.2 (r'+m') (by omega) (by omega)
    have w := rows (r'+m') (by omega) (by omega)
    rw [es]
    rcases le_total k i with q|q
    · have := w.spread low i iQ (i-k) (by omega)
      rw [show (i:ℤ)-((i-k:ℕ):ℤ) = k by omega] at this
      omega
    · have := w.spread_up low i (k-i) (by omega)
      rw [show (i:ℤ)+((k-i:ℕ):ℤ) = k by omega] at this
      omega

end
end Gacs.Paper.SteadyBirth
