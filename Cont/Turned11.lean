module

public import Cont.Turned10

/-! **The ages of the new row.**

`Row.slow`: a member of the row goes one age up in 132 changes at least, and its changes are a lower dwell apart:
132 * (age at n) ≤ 132 * (age at m) + 132 + K with K * lowN ≤ n - m + lowN.
`Clean.new_row`: at the dates up to 2 * 10^12 upper dwells after the last conversion the row is whole, every member is below
the last ages, and the age of the centre is at most 3Q/4. The last conversion leaves a member of age 0, the layering bounds the
age of the centre by Q/2 at that date, and `Row.slow` bounds its rise. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N M n m i q : ℕ} {t u w : Time} {D : Bool}

/-- **A member of the row ages slowly.** -/
theorem Row.slow (R : Row j z a N D) (V : Sight j z a N D) (sites : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → Site j (pt j z k) a N)
    (mn : m ≤ n) (nN : n ≤ N) (mem : ∀ q, m ≤ q → q ≤ n → tMem j z a N D i q)
    (low : ∀ q, m ≤ q → q ≤ n → tAge j z a D i q+2 ≤ j.s.U) :
    ∃ K, 132*tAge j z a D i n ≤ 132*tAge j z a D i m+132+K ∧ K*lowN j.s+m ≤ n+lowN j.s := by
  have key : ∃ K, 132*tAge j z a D i n+tWait j z a D i m ≤ 132*tAge j z a D i m+tWait j z a D i n+K ∧
      (K = 0 ∨ ∃ K' c', K = K'+1 ∧ m < c' ∧ c' ≤ n ∧ switch j.A.h (pt j z (spot j D i)) (date a c') ∧
        m+1+K'*lowN j.s ≤ c') := by
    induction n, mn using Nat.le_induction with
    | base => exact ⟨0,le_rfl,.inl rfl⟩
    | succ n mn ih =>
      obtain ⟨K,le,far⟩ := ih (by omega) (fun q x y => mem q x (by omega)) (fun q x y => low q x (by omega))
      have x := mem n mn (by omega)
      have y := mem (n+1) (by omega) le_rfl
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
      by_cases st : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
      · have e1 : tAge j z a D i (n+1) = tAge j z a D i n := by
          unfold tAge cellAt atCell
          rw [st]
        have e2 : tWait j z a D i (n+1) = tWait j z a D i n := by
          unfold tWait
          rw [st]
        refine ⟨K,by rw [e1,e2]; exact le,far.imp id fun ⟨K',c',h1,h2,h3,h4⟩ => ⟨K',c',h1,h2,by omega,h4⟩⟩
      have S := sites _ k0 kQ
      have far' : ∃ K', K+1 = K'+1 ∧ m < n+1 ∧ n+1 ≤ n+1 ∧ switch j.A.h (pt j z (spot j D i)) (date a (n+1)) ∧
          m+1+K'*lowN j.s ≤ n+1 := by
        refine ⟨K,rfl,by omega,le_rfl,step_switch st,?_⟩
        rcases far with rfl|⟨K',c',rfl,h2,h3,h4,h5⟩
        · omega
        · have gap := S.spaced (by omega : n+1 ≤ N) h3 h4 (step_switch st) x.2.2.live
          rw [Nat.succ_mul]
          omega
      obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ (by omega : n+1 ≤ N) st y.2.2.live
      have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
        j.physical (atTime j.A.h u) _ _ r.called
      have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .member := ((claim_congr same).mpr x.2.2).1
      have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i n := by
        change atCell j.A ⟨pt j z (spot j D i),u⟩ = atCell j.A ⟨pt j z (spot j D i),date a n⟩
        unfold atCell
        rw [same]
      have wr : (j.readControl (pt j z (spot j D i)) u).center.2.marchWait.val = tWait j z a D i n := by
        change (j.cell (j.A.h (pt j z (spot j D i)) u)).2.marchWait.val = _
        rw [same]
        rfl
      have ln : (cellAt j z a D i n).age.val+2 ≤ j.s.U := low n mn (by omega)
      have lowc : (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val < j.s.U-1 := by rw [hc]; omega
      refine ⟨K+1,?_,.inr (far'.imp fun K' h => ⟨n+1,h⟩)⟩
      rcases plain_march f g y.2.2.1 lowc (by rw [hc]; exact V.cold i n x) with ⟨one,_,ag,wn⟩|⟨_,ag,wn⟩
      · have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val+1 := ag
        rw [hc] at new
        have new' : tAge j z a D i (n+1) = tAge j z a D i n+1 := new
        have wn' : tWait j z a D i (n+1) = 132 := wn
        rw [wr] at one
        omega
      · have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val := ag
        rw [hc] at new
        have new' : tAge j z a D i (n+1) = tAge j z a D i n := new
        have wn' : tWait j z a D i (n+1) = _ := wn
        rw [wr] at wn'
        have : tWait j z a D i n ≤ tWait j z a D i (n+1)+1 := by
          rw [wn']
          split_ifs <;> omega
        omega
  obtain ⟨K,le,far⟩ := key
  have lim : tWait j z a D i n < 133 := (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2.marchWait.isLt
  refine ⟨K,by omega,?_⟩
  rcases far with rfl|⟨K',c',rfl,h2,h3,_,h5⟩
  · omega
  · rw [Nat.succ_mul]
    omega

namespace Clean
variable (C : Clean j z a N) (R : Row j z a N D) (Cd : Cold j z a N D) (Qt : Hush j z a N D) (Lw : Low j z a N D)
include C R Cd Qt Lw

/-- **The new row after its last conversion.** Position i₀ holds the arm cell at date q and all positions are claims at
date q+1. Then at each date n up to 2 * 10^12 upper dwells later the row is whole, all ages are below the last ages and the
centre is at most at age 3Q/4. -/
theorem new_row {s i₀ : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (wide : 160000000000000000 ≤ j.s.Q) (sq : s ≤ q) (x : tArm j z a N D i₀ q)
    (all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (q+1)))
    (qn : q+1 ≤ n) (near : n ≤ q+1+2000000000000*highN j.s) (nN : n ≤ N) :
    whole j z a n ∧ (∀ k : ℤ, 0 ≤ k → k < j.s.Q → (cellAt j z a true k.toNat n).age.val+1 < j.s.U) ∧
      4*(cellAt j z a true (j.s.Q/2) n).age.val ≤ 3*j.s.Q := by
  have now : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a n) := fun k k0 kQ =>
    C.stays R Cd Qt Lw sH fill link k0 kQ qn nN (all k k0 kQ)
  have mem : ∀ i, i < j.s.Q → ∀ r, q+1 ≤ r → r ≤ n → tMem j z a N D i r := fun i iQ r qr rn => by
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
    exact ⟨iQ,by omega,C.stays R Cd Qt Lw sH fill link k0 kQ qr (by omega) (all _ k0 kQ)⟩
  have age : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∃ i, i < j.s.Q ∧ spot j D i = k ∧
      cellAt j z a true k.toNat n = cellAt j z a D i n := by
    intro k k0 kQ
    obtain ⟨i,iQ,e⟩ := spot_onto (j := j) k0 kQ D
    refine ⟨i,iQ,e,?_⟩
    unfold cellAt
    rw [e]
    simp only [spot,ite_true]
    rw [show ((k.toNat:ℕ):ℤ) = k by omega]
  refine ⟨C.whole_now R Cd Qt Lw sH fill link (by omega) nN now,fun k k0 kQ => ?_,?_⟩
  · obtain ⟨i,iQ,_,e⟩ := age k k0 kQ
    rw [e]
    have : (cellAt j z a D i n).age.val+3 ≤ j.s.U := Lw i n (mem i iQ n qn le_rfl)
    omega
  -- the centre
  obtain ⟨c,cQ,ce,e⟩ := age ((j.s.Q/2:ℕ):ℤ) (by omega) (by omega)
  rw [Int.toNat_natCast] at e
  rw [e]
  have cc : c ≤ j.s.Q/2 ∧ j.s.Q ≤ c+1+j.s.Q/2 := by
    cases D <;> simp only [spot,Bool.false_eq_true,ite_false,ite_true] at ce <;> omega
  have y : tMem j z a N D i₀ (q+1) := mem i₀ x.1 (q+1) le_rfl qn
  have z0 := (R.wait (by omega) (by omega) x y).2.1
  have step : ∀ i, i+1 < j.s.Q → tAge j z a D (i+1) (q+1) ≤ tAge j z a D i (q+1)+1 ∧
      tAge j z a D i (q+1) ≤ tAge j z a D (i+1) (q+1)+1 := by
    intro i iQ
    have L := ((C.layered R Cd Qt Lw sH fill link (q+1) (by omega)).2 (by omega) i iQ).2
      (mem i (by omega) (q+1) le_rfl qn) (mem (i+1) iQ (q+1) le_rfl qn)
    by_cases ld : tLead j D i
    · have := L.1 ld; omega
    · have := L.2 ld; omega
  have lip : ∀ r i, i+r < j.s.Q → tAge j z a D (i+r) (q+1) ≤ tAge j z a D i (q+1)+r ∧
      tAge j z a D i (q+1) ≤ tAge j z a D (i+r) (q+1)+r := by
    intro r
    induction r with
    | zero => exact fun i _ => ⟨le_rfl,le_rfl⟩
    | succ r ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := step (i+r) (by omega)
      rw [← Nat.add_assoc]
      omega
  have start : tAge j z a D c (q+1) ≤ j.s.Q/2 := by
    have x1 := x.1
    rcases le_total c i₀ with h|h
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have := (lip r c x1).2
      omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have := (lip r i₀ cQ).1
      omega
  obtain ⟨K,le,far⟩ := R.slow (C.sight Cd) C.rowsites qn nN (fun r x y => mem c cQ r x y)
    (fun r x y => by have := Lw c r (mem c cQ r x y); omega)
  have small : K ≤ 2100000000000 := by
    by_contra big
    have := Nat.mul_le_mul_right (lowN j.s) (show 2100000000001 ≤ K by omega)
    have := ratio j.s
    have := low_pos j.s
    omega
  change 4*tAge j z a D c n ≤ 3*j.s.Q
  omega

end Clean
end
end Gacs.Paper.SteadyBirth
