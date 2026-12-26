module

public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! **Two neighbouring climbers stay together.** A: the climber nearer the root, B: the one outside it. They touch while
B ≤ A ≤ B+1. Each goes up only by a write, and each write has reads up to H dates back. A read which shows the touch lets a
climber go up only when the touch stays. Reads which came before the touch know nothing of it, so a first touch may be lost.
But whoever is ahead stays ahead, and its own clock forces a write all of whose reads show the touch. From then on the touch
stays. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth

structure Pairing (H N : ℕ) (A B : ℕ → ℕ) (WX WY : ℕ → Prop) (RX RY : ℕ → ℕ → Prop) : Prop where
  upA : ∀ m n, m ≤ n → n ≤ N → A m ≤ A n
  upB : ∀ m n, m ≤ n → n ≤ N → B m ≤ B n
  slowA : ∀ m, m+H ≤ N → A (m+H) ≤ A m+1
  slowB : ∀ m, m+H ≤ N → B (m+H) ≤ B m+1
  recentX : ∀ n q, H ≤ n → RX n q → q ≤ n ∧ n < q+H
  recentY : ∀ n q, H ≤ n → RY n q → q ≤ n ∧ n < q+H
  fireA : ∀ n, H ≤ n → n+1 ≤ N → A (n+1) ≠ A n → WX n ∧ A (n+1) = A n+1 ∧ ∃ q, RX n q ∧ A q = A n ∧
    (B q ≤ A q → A q ≤ B q+1 → A q ≤ B q)
  fireB : ∀ n, H ≤ n → n+1 ≤ N → B (n+1) ≠ B n → WY n ∧ B (n+1) = B n+1 ∧ ∃ q, RY n q ∧ B q = B n ∧
    (B q ≤ A q → A q ≤ B q+1 → B q+1 ≤ A q)
  /-- the reads of a later write come after the write before -/
  orderX : ∀ m n q, H ≤ m → m < n → n+1 ≤ N → WX m → RX n q → m+1 ≤ q
  orderY : ∀ m n q, H ≤ m → m < n → n+1 ≤ N → WY m → RY n q → m+1 ≤ q
  heedX : ∀ m, H ≤ m → m+266*H ≤ N → ∃ n, m ≤ n ∧ n < m+266*H ∧ WX n ∧ (∃ q, RX n q) ∧
    ∀ q, RX n q → B q ≤ A q ∧ A q ≤ B q+1
  heedY : ∀ m, H ≤ m → m+266*H ≤ N → ∃ n, m ≤ n ∧ n < m+266*H ∧ WY n ∧ (∃ q, RY n q) ∧
    ∀ q, RY n q → B q ≤ A q ∧ A q ≤ B q+1

namespace Pairing
variable {H N n : ℕ} {A B : ℕ → ℕ} {WX WY : ℕ → Prop} {RX RY : ℕ → ℕ → Prop}
variable (P : Pairing H N A B WX WY RX RY)
include P

theorem ahead (w : ∀ n, H ≤ n → n ≤ 2*H → B n ≤ A n) : ∀ n, H ≤ n → n ≤ N → B n ≤ A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn nN
    rcases Nat.lt_or_ge (2*H) n with big|small
    swap
    · exact w n hn small
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have prev := ih m (by omega) (by omega) (by omega)
    have a := P.upA m (m+1) (by omega) nN
    by_cases e : B (m+1) = B m
    · omega
    obtain ⟨_,s,q,r,bq,c⟩ := P.fireB m (by omega) nN e
    obtain ⟨qm,mq⟩ := P.recentY m q (by omega) r
    have b := ih q (by omega) (by omega) (by omega)
    have aq := P.upA q m qm (by omega)
    by_contra! no
    have := c b (by omega)
    omega

theorem below (w : ∀ n, H ≤ n → n ≤ 2*H → A n ≤ B n+1) : ∀ n, H ≤ n → n ≤ N → A n ≤ B n+1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn nN
    rcases Nat.lt_or_ge (2*H) n with big|small
    swap
    · exact w n hn small
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have prev := ih m (by omega) (by omega) (by omega)
    have a := P.upB m (m+1) (by omega) nN
    by_cases e : A (m+1) = A m
    · omega
    obtain ⟨_,s,q,r,aq,c⟩ := P.fireA m (by omega) nN e
    obtain ⟨qm,mq⟩ := P.recentX m q (by omega) r
    have b := ih q (by omega) (by omega) (by omega)
    have bq := P.upB q m qm (by omega)
    by_contra! no
    have := c (by omega) b
    omega

theorem touch_a (room : 269*H ≤ N) (w : ∀ n, H ≤ n → n ≤ N → B n ≤ A n) (late : 269*H ≤ n) (nN : n ≤ N) : A n ≤ B n+1 := by
  obtain ⟨n₀,l,h,wr,⟨q₀,r₀⟩,all⟩ := P.heedX (3*H) (by omega) (by omega)
  obtain ⟨a0,b0⟩ := P.recentX n₀ q₀ (by omega) r₀
  suffices ∀ k, q₀+k ≤ N → A (q₀+k) ≤ B (q₀+k)+1 by
    have := this (n-q₀) (by omega)
    rwa [show q₀+(n-q₀) = n by omega] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro kN
    rcases k with _|k
    · exact (all q₀ r₀).2
    have prev := ih k (by omega) (by omega)
    have b := P.upB (q₀+k) (q₀+(k+1)) (by omega) kN
    by_cases e : A (q₀+k+1) = A (q₀+k)
    · change A (q₀+k+1) ≤ B (q₀+k+1)+1
      change B (q₀+k) ≤ B (q₀+k+1) at b
      omega
    obtain ⟨wk,s,q,r,aq,c⟩ := P.fireA (q₀+k) (by omega) kN e
    obtain ⟨qm,mq⟩ := P.recentX _ q (by omega) r
    have near : A q ≤ B q+1 := by
      rcases Nat.lt_trichotomy (q₀+k) n₀ with g|g|g
      · have := P.orderX (q₀+k) n₀ q₀ (by omega) g (by omega) wk r₀
        omega
      · exact (all q (g ▸ r)).2
      · have := P.orderX n₀ (q₀+k) q (by omega) g kN wr r
        have := ih (q-q₀) (by omega) (by omega)
        rwa [show q₀+(q-q₀) = q by omega] at this
    have := c (w q (by omega) (by omega)) near
    have bq := P.upB q (q₀+k) qm (by omega)
    change A (q₀+k+1) ≤ B (q₀+k+1)+1
    change B (q₀+k) ≤ B (q₀+k+1) at b
    omega

theorem touch_b (room : 269*H ≤ N) (w : ∀ n, H ≤ n → n ≤ N → A n ≤ B n+1) (late : 269*H ≤ n) (nN : n ≤ N) : B n ≤ A n := by
  obtain ⟨n₀,l,h,wr,⟨q₀,r₀⟩,all⟩ := P.heedY (3*H) (by omega) (by omega)
  obtain ⟨a0,b0⟩ := P.recentY n₀ q₀ (by omega) r₀
  suffices ∀ k, q₀+k ≤ N → B (q₀+k) ≤ A (q₀+k) by
    have := this (n-q₀) (by omega)
    rwa [show q₀+(n-q₀) = n by omega] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro kN
    rcases k with _|k
    · exact (all q₀ r₀).1
    have prev := ih k (by omega) (by omega)
    have b := P.upA (q₀+k) (q₀+(k+1)) (by omega) kN
    change A (q₀+k) ≤ A (q₀+k+1) at b
    change B (q₀+k+1) ≤ A (q₀+k+1)
    by_cases e : B (q₀+k+1) = B (q₀+k)
    · omega
    obtain ⟨wk,s,q,r,bq,c⟩ := P.fireB (q₀+k) (by omega) kN e
    obtain ⟨qm,mq⟩ := P.recentY _ q (by omega) r
    have near : B q ≤ A q := by
      rcases Nat.lt_trichotomy (q₀+k) n₀ with g|g|g
      · have := P.orderY (q₀+k) n₀ q₀ (by omega) g (by omega) wk r₀
        omega
      · exact (all q (g ▸ r)).1
      · have := P.orderY n₀ (q₀+k) q (by omega) g kN wr r
        have := ih (q-q₀) (by omega) (by omega)
        rwa [show q₀+(q-q₀) = q by omega] at this
    have := c near (w q (by omega) (by omega))
    have aq := P.upA q (q₀+k) qm (by omega)
    omega

/-- **After 269 H the two touch, and it stays so.** -/
theorem touch (late : 269*H ≤ n) (nN : n ≤ N) : B n ≤ A n ∧ A n ≤ B n+1 := by
  by_cases a : ∀ n, H ≤ n → n ≤ 2*H → B n ≤ A n
  · have w := P.ahead a
    exact ⟨w n (by omega) nN,P.touch_a (by omega) w late nN⟩
  by_cases b : ∀ n, H ≤ n → n ≤ 2*H → A n ≤ B n+1
  · have w := P.below b
    exact ⟨P.touch_b (by omega) w late nN,w n (by omega) nN⟩
  exfalso
  push Not at a b
  obtain ⟨m,m1,m2,m3⟩ := a
  obtain ⟨k,k1,k2,k3⟩ := b
  have sA := P.slowA H (by omega)
  have sB := P.slowB H (by omega)
  have a1 := P.upA H m m1 (by omega)
  have a2 := P.upA H k k1 (by omega)
  have a3 := P.upA m (H+H) (by omega) (by omega)
  have a4 := P.upA k (H+H) (by omega) (by omega)
  have b1 := P.upB H m m1 (by omega)
  have b2 := P.upB H k k1 (by omega)
  have b3 := P.upB m (H+H) (by omega) (by omega)
  have b4 := P.upB k (H+H) (by omega) (by omega)
  rcases le_total m k with l|l
  · have := P.upB m k l (by omega)
    omega
  · have := P.upA k m l (by omega)
    omega

end Pairing
end Gacs.Paper.SteadyBirth
