module

public import Cont.Twophase
public import Cont.Oldgone

/-! **A whole row is soon at rest for its arm.** Within `restN` dates after a whole stretch the row either loses its centre, or for `freeN` dates no
pitch has an age in the last 14000·Q ages below the last one: it is well below them, or it has begun a new period, or it stands at
the last age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m w₀ : ℕ} {b₀ : Bool}

/-- The rest which an old arm needs to come to its end. -/
def freeN (j : Stage p d) : ℕ := 2000000*(j.s.Q*highN j.s)

def restN (j : Stage p d) : ℕ := 800000000*(j.s.Q*highN j.s)

/-- No claim of the row has an age in the last 14000·Q ages below the last one. -/
def restful (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop := ∀ k, claim j z k (date a n) → rowAge j z a k n+14000*j.s.Q < j.s.U ∨ rowAge j z a k n+1 = j.s.U

theorem two_size (wide : 160000000000000000 ≤ j.s.Q) : twoN j (3000001*j.s.Q)+2819*highN j.s+freeN j+4*highN j.s ≤ restN j := by
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have e : twoN j (3000001*j.s.Q) = 792002536*(j.s.Q*highN j.s)+534*highN j.s := by unfold twoN topM; ring
  rw [e]
  unfold freeN restN
  omega

theorem Window.root_calm (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K)
    (wide : 160000000000000000 ≤ j.s.Q) (late : j.s.Q*(266*highN j.s) ≤ w₀) (row : ∀ i, w₀ ≤ i → i ≤ w₀+2819*highN j.s → whole j z a i)
    (arm : ∀ m n, w₀ ≤ n → n ≤ N → Ext.aboveAt j (endOf j z b₀) b₀ (growAt j.s-j.s.Q) a m n →
      j.s.U ≤ Ext.ageAt j (endOf j z b₀) b₀ a m n+13000*j.s.Q)
    (room : w₀+restN j ≤ N) :
    (∃ e, w₀ ≤ e ∧ e+freeN j ≤ w₀+restN j ∧ ∀ n, e ≤ n → n ≤ e+freeN j → restful j z a n) ∨
      ∃ b, w₀+2819*highN j.s ≤ b ∧ b < w₀+restN j ∧ (∀ i, w₀ ≤ i → i ≤ b → whole j z a i) ∧
        ∃ x, ¬claim j z (exitSite j x) (date a (b+1)) := by
  have two := two_le j
  have H := highN_pos j
  have big := big_age W.fund
  have gp := grow_place W.fund
  have cf := compute_far W.fund K
  have rat : 402*highN j.s ≤ 403*lowN j.s := SteadyBirth.ratio j.s
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have ts := two_size (j := j) wide
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = w₀+2819*highN j.s := ⟨_,rfl⟩
  by_cases all : ∀ i, w₀ ≤ i → i ≤ m₀+twoN j (3000001*j.s.Q)+freeN j → whole j z a i
  swap
  · right
    push Not at all
    have ex : ∃ i, w₀ ≤ i ∧ i ≤ m₀+twoN j (3000001*j.s.Q)+freeN j ∧ ¬whole j z a i := all
    obtain ⟨x,y,h⟩ := Nat.find_spec ex
    have least := fun i h => Nat.find_min ex (m := i) h
    generalize Nat.find ex = c at *
    have mc : m₀ < c := by
      by_contra! q
      exact h (row c x (by omega))
    obtain ⟨b,rfl⟩ : ∃ b, c = b+1 := ⟨c-1,by omega⟩
    have rows : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i := fun i wi iN => by
      by_contra q
      exact least i (by omega) ⟨wi,by omega,q⟩
    exact ⟨b,by omega,by omega,rows,W.breaks (by omega) (by omega) (by omega) rows (by omega) h⟩
  left
  have cold : ∀ i, m₀ ≤ i → i ≤ m₀+twoN j (3000001*j.s.Q)+freeN j → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
      (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 := fun i mi iN =>
    T w₀ i (by omega) (by omega) fun i' x y => all i' x (by omega)
  have slack : freeN j ≤ 2010000*j.s.Q*lowN j.s := by
    have r2 := Nat.mul_le_mul_left j.s.Q rat
    have e1 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
    have e2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
    have e3 : 2010000*j.s.Q*lowN j.s = 2010000*(j.s.Q*lowN j.s) := by ring
    unfold freeN
    omega
  by_cases high : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k m₀+3000000*j.s.Q
  swap
  · -- the row is well below its last ages
    push Not at high
    refine ⟨m₀,by omega,by omega,fun n x y k c => .inl ?_⟩
    have cr := claim_range c
    have s := W.slow_by (ext_site (R k cr.1 cr.2)) (m := m₀) (n := n) (by omega) cr.1 cr.2 x (by omega)
      (fun i x y => whole.claims (all i (by omega) (by omega)) cr.1 cr.2) (fun i x y => cold i x (by omega) k cr.1 cr.2)
      (r := 2010000*j.s.Q) (by omega)
    have := high k cr.1 cr.2
    omega
  obtain ⟨k₁,k0,kQ,hk⟩ := high
  by_cases yg : ∃ i, m₀ ≤ i ∧ i ≤ m₀+twoN j (3000001*j.s.Q) ∧ young j z a i
  · obtain ⟨i,x,y,yg⟩ := yg
    refine ⟨i,by omega,by omega,fun n x' y' k c => .inl ?_⟩
    have cr := claim_range c
    have h := (W.young_long T R (w₀ := w₀) (by omega) (by omega) (by omega) (fun i' x y => all i' x (by omega)) yg (L := 2010000*j.s.Q) (by omega)
      n x' (by omega) (by omega)).2 k cr.1 cr.2
    omega
  push Not at yg
  have key := tallm_or_young (M := 3000000*j.s.Q) (m₀ := m₀) (N := m₀+twoN j (3000001*j.s.Q)) (by omega) (W.trunc (by omega)) (by omega)
    (fun i x y => all i (by omega) (by omega)) (fun i x y => cold i x (by omega)) k0 kQ hk yg
  have H' : Tallm j z a m₀ (m₀+twoN j (3000001*j.s.Q)) (14000000000*j.s.Q) := ⟨le_rfl,by omega,by omega,
    fun i x y => all i (by omega) (by omega),fun i x y => cold i x (by omega),fun i x y k k0 kQ => by
      have := (key i x y).1 k k0 kQ; omega⟩
  have r0 : ∀ k : ℕ, k < j.s.Q → j.s.U ≤ virt j z a (k:ℤ) m₀+3000001*j.s.Q := fun k kQ => by
    have := (key m₀ le_rfl (by omega)).1 k (by omega) (by omega)
    unfold virt
    split_ifs <;> omega
  have W' : Window j z a (m₀+twoN j (3000001*j.s.Q)) := W.trunc (by omega)
  have top := H'.top_two (b₀ := b₀) (n := m₀+twoN j (3000001*j.s.Q)) W' (by omega) (by omega) (fun b k kQ => site_trunc (A b k kQ) (by omega)) r0 (by omega)
    (by omega) (by omega) (fun m n x y ab => by have := arm m n (by omega) (by omega) ab; omega) le_rfl le_rfl
  -- every pitch has crossed, or is at the last age; so it stays, as the row stays whole
  refine ⟨m₀+twoN j (3000001*j.s.Q),by omega,by omega,?_⟩
  have stay : ∀ n, m₀+twoN j (3000001*j.s.Q) ≤ n → n ≤ m₀+twoN j (3000001*j.s.Q)+freeN j → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
      rowAge j z a k n ≤ j.s.Q+2010000*j.s.Q ∨ rowAge j z a k n+1 = j.s.U := by
    intro n x y k k0 kQ
    by_contra bad
    push Not at bad
    have ex : ∃ q, m₀+twoN j (3000001*j.s.Q) ≤ q ∧ q ≤ n ∧ rowAge j z a k q+1 ≠ j.s.U := ⟨n,x,le_rfl,bad.2⟩
    have sp := Nat.find_spec ex
    have least := fun i h => Nat.find_min ex (m := i) h
    generalize Nat.find ex = q at sp least
    obtain ⟨q1,q2,ne⟩ := sp
    have new : rowAge j z a k q ≤ j.s.Q := by
      rcases Nat.eq_or_lt_of_le q1 with e|l
      · have := top k k0 kQ
        rw [← e] at ne ⊢
        omega
      · have b := not_not.mp fun h => least (q-1) (by omega) ⟨by omega,by omega,h⟩
        have w := W.age_walk (k := k) (n := q-1) (by omega) (by omega) k0 kQ (whole.claims (all _ (by omega) (by omega)) k0 kQ)
          (whole.claims (all _ (by omega) (by omega)) k0 kQ) (cold _ (by omega) (by omega) k k0 kQ)
        rw [Nat.sub_add_cancel (by omega)] at w
        have := age_top j z a k q
        omega
    have s := W.slow_by (ext_site (R k k0 kQ)) (m := q) (n := n) (by omega) k0 kQ q2 (by omega)
      (fun i x y => whole.claims (all i (by omega) (by omega)) k0 kQ) (fun i x y => cold i (by omega) (by omega) k k0 kQ)
      (r := 2010000*j.s.Q) (by omega)
    omega
  exact fun n x y k c => by
    have cr := claim_range c
    rcases stay n x y k cr.1 cr.2 with h|h
    · left; omega
    · right; exact h

end
end Gacs.Paper.SteadyBirth
