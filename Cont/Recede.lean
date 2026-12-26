module

public import Cont.Duel

/-! A doomed edge below the level where it can be helped loses a slot in bounded time. The other side can delay it only by
dying next to it, and then it must be able to come back. Its own marks rule that out after one more mark time. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}

theorem Doomed.lower {P : ℕ} {a : Row} {s b q : ℤ} (h : Doomed Q P s b q a) (off : a.cell q = none) :
    Doomed Q P s b (q-1) a := by
  obtain ⟨m,r,k,l,f⟩ := h
  have : r ≠ q := by rintro rfl; exact k.tip off
  exact ⟨m,r,k,by omega,f⟩

/-- When slot q is not free yet, it is the tip. -/
theorem Doomed.reach {P : ℕ} {a : Row} {s b q : ℤ} (h : Doomed Q P s b q a) (n : ¬Doomed Q P s b (q-1) a) :
    ∃ m, Held Q P a s b m q := by
  obtain ⟨m,r,k,l,f⟩ := h
  have : r = q := by by_contra e; exact n ⟨m,r,k,by omega,f⟩
  exact ⟨m,this ▸ k⟩

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

/-- The left edge is doomed and ends at q at the latest. On the right all cells below p are marked. -/
def Low (_ : Duel Q M D x y tx ty T N) (P P' : ℕ) (s b s' b' q p : ℤ) (w : ℕ) : Prop :=
  Doomed Q P s b q (x w) ∧ Upto Q P' s' b' p (y w)

def Done (_ : Duel Q M D x y tx ty T N) (P P' : ℕ) (s s' : ℤ) (w : ℕ) : Prop :=
  Over Q P s (x w) ∨ Over Q P' s' (y w)

/-- The tip on the right which is helped faces a living cell on the left. -/
theorem faces {t : ℕ} (tN : t < N) {q i m' r' : ℤ} (h : Doomed Q P s b q (x t)) (h' : Held Q P' (y t) s' b' m' r')
    (k : ty t i) (mi : m' ≤ i) : Q-2-q ≤ i ∧ (x (t+1)).cell (Q-2-i) = none := by
  obtain ⟨m,r,c,l,_⟩ := h
  obtain ⟨_,on,off⟩ := (R.swap.touch tN h' k).resolve_right (by omega)
  have := c.inside on
  exact ⟨by omega,off⟩

theorem left_next (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) {q p : ℤ} (low : 2*q < (Q-2)+(s-b)-(s'-b'))
    (h : Doomed Q P s b q (x t)) (h' : Upto Q P' s' b' p (y t)) :
    Doomed Q P s b q (x (t+1)) ∨ Over Q P s (x (t+1)) := by
  refine R.doom_next b0 tN h fun e i c0 soft => ?_
  obtain ⟨m,r,c,l,_⟩ := h
  obtain ⟨m',r',c',_⟩ := h'
  have := R.soft_high tN c0 c' soft c0.chain.order
  omega

theorem low_next (b0 : 0 ≤ b) (b0' : 0 ≤ b') {t : ℕ} (tN : t < N) {q p : ℤ} (low : 2*q < (Q-2)+(s-b)-(s'-b'))
    (pq : p ≤ Q-2-q) (h : R.Low P P' s b s' b' q p t) :
    R.Low P P' s b s' b' q p (t+1) ∨ R.Done P P' s s' (t+1) := by
  rcases R.left_next b0 tN low h.1 h.2 with a|a
  · rcases R.swap.up_next b0' tN h.2 (fun m i c soft => pq.trans (R.faces tN h.1 c soft.1 c.chain.order).1) with c|c
    · exact .inl ⟨a,c⟩
    · exact .inr (.inr c)
  · exact .inr (.inl a)

/-- One slot is lost in two mark times and two deaths. -/
theorem recede (b0 : 0 ≤ b) (b0' : 0 ≤ b') {q : ℤ} (low : 2*q < (Q-2)+(s-b)-(s'-b')) {t : ℕ} (tN : t ≤ N)
    (h : R.Low P P' s b s' b' q (Q-2-q) t) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+2*(M+D) ∧
      (R.Low P P' s b s' b' (q-1) (Q-2-(q-1)) u ∨ R.Done P P' s s' u ∨ u = N) := by
  have eq : Q-2-(Q-2-q) = q := by ring
  have hit {w : ℕ} (wN : w < N) (h : R.Low P P' s b s' b' q (Q-2-q) w) (k : ty w (Q-2-q))
      (at' : ∃ m r, Held Q P' (y w) s' b' m r ∧ m ≤ Q-2-q) :
      R.Done P P' s s' (w+1) ∨ R.Low P P' s b s' b' (q-1) (Q-2-q) (w+1) := by
    rcases R.low_next b0 b0' wN low le_rfl h with a|a
    · obtain ⟨m,r,c,mi⟩ := at'
      have off := (R.faces wN h.1 c k mi).2
      rw [eq] at off
      exact .inr ⟨a.1.lower off,a.2⟩
    · exact .inl a
  -- The end of the argument: the next slot on the right is marked as well.
  have last (v : ℕ) (vN : v ≤ N) (k : R.Low P P' s b s' b' (q-1) (Q-2-q) v) :
      ∃ u, v ≤ u ∧ u ≤ N ∧ T u ≤ T v+M ∧
        (R.Low P P' s b s' b' (q-1) (Q-2-(q-1)) u ∨ R.Done P P' s s' u ∨ u = N) := by
    obtain ⟨u,a,c,d,e⟩ := stage' (N := N) (A := R.Low P P' s b s' b' (q-1) (Q-2-q))
      (B := fun w => Upto Q P' s' b' (Q-2-q+1) (y w)) (E := R.Done P P' s s') (W := fun w => Waiting (y w) (Q-2-q))
      (S := fun w => Soft Q (y w) (x w) (ty w) (Q-2-q))
      (fun w l k => R.low_next b0 b0' l (by omega) (by omega) k)
      (fun w l k => (k.2.see (R.right w l)).imp_right .inr)
      (fun w l k n soft => by
        obtain ⟨m,r,c,mi,_⟩ := k.2.reach n
        have := (R.faces l k.1 c soft.1 mi).1; omega) (N-v) v (by omega) k
    exact ⟨u,a,c,R.waitR _ _ _ a c d,e.imp_left fun k => ⟨k.1.1,by rw [show Q-2-(q-1) = Q-2-q+1 by ring]; exact k.2⟩⟩
  obtain ⟨u1,a1,c1,d1,e1⟩ := stage' (N := N) (A := R.Low P P' s b s' b' q (Q-2-q))
    (B := fun w => Upto Q P' s' b' (Q-2-q+1) (y w))
    (E := fun w => R.Done P P' s s' w ∨ R.Low P P' s b s' b' (q-1) (Q-2-q) w) (W := fun w => Waiting (y w) (Q-2-q))
    (S := fun w => Soft Q (y w) (x w) (ty w) (Q-2-q))
    (fun w l k => (R.low_next b0 b0' l low le_rfl k).imp_right .inl)
    (fun w l k => (k.2.see (R.right w l)).imp_right .inr) (fun w l k n soft => by
      obtain ⟨m,r,c,mi,_⟩ := k.2.reach n
      exact hit l k soft.1 ⟨m,r,c,mi⟩) (N-t) t (by omega) h
  have t1 := R.waitR _ _ _ a1 c1 d1
  have close (v : ℕ) (tv : t ≤ v) (vN : v ≤ N) (c : T v ≤ T t+M+2*D)
      (k : R.Done P P' s s' v ∨ R.Low P P' s b s' b' (q-1) (Q-2-q) v) :
      ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+2*(M+D) ∧
        (R.Low P P' s b s' b' (q-1) (Q-2-(q-1)) u ∨ R.Done P P' s s' u ∨ u = N) := by
    rcases k with k|k
    · exact ⟨v,tv,vN,by omega,.inr (.inl k)⟩
    · obtain ⟨u,a,c',d,e⟩ := last v vN k
      exact ⟨u,tv.trans a,c',by omega,e⟩
  rcases e1 with ⟨low1,up1⟩|e1|e1
  rotate_left
  · exact close u1 a1 c1 (by omega) e1
  · exact ⟨u1,a1,c1,by omega,.inr (.inr e1)⟩
  by_cases here : (x u1).cell q = none
  · exact close u1 a1 c1 (by omega) (.inr ⟨low1.1.lower here,low1.2⟩)
  have both : Doomed Q P' s' b' (Q-2-q) (y u1) := by
    obtain ⟨m',r',k,f⟩ := up1
    have := R.apart u1 c1 q r' here k.tip
    exact ⟨m',r',k,by omega,fun i z a c hz => f i z a c (by omega) hz⟩
  obtain ⟨u2,a2,c2,d2,e2⟩ := stage' (N := N)
    (A := fun w => Doomed Q P s b q (x w) ∧ Doomed Q P' s' b' (Q-2-q) (y w))
    (B := fun w => Doomed Q P' s' b' (Q-2-q-1) (y w))
    (E := fun w => R.Done P P' s s' w ∨ R.Low P P' s b s' b' (q-1) (Q-2-q) w) (W := fun w => Struck (y w) (Q-2-q))
    (S := fun w => ty w (Q-2-q))
    (fun w l k => by
      by_cases touch : ty w (Q-2-q) ∧ ∃ m r, Held Q P' (y w) s' b' m r ∧ m ≤ Q-2-q
      · exact .inr (hit l ⟨k.1,k.2.upto⟩ touch.1 touch.2)
      rcases R.left_next b0 l low k.1 (k.2.upto (p := 0)) with a|a
      · rcases R.swap.doom_next b0' l k.2 (fun m i c0 soft => by
          have := (R.faces l k.1 c0 soft.1 c0.chain.order).1
          rcases this.lt_or_eq with g|g
          · exact g
          · exact absurd ⟨g ▸ soft.1,m,i,c0,g ▸ c0.chain.order⟩ touch) with c|c
        · exact .inl ⟨a,c⟩
        · exact .inr (.inl (.inr c))
      · exact .inr (.inl (.inl a)))
    (fun w l k => (k.2.see (R.right w l)).imp_right .inr) (fun w l k n touch => by
      obtain ⟨m,c0⟩ := k.2.reach n
      exact hit l ⟨k.1,k.2.upto⟩ touch ⟨m,_,c0,c0.chain.order⟩)
    (N-u1) u1 (by omega) ⟨low1.1,both⟩
  have t2 := R.fallR _ _ _ a2 c2 d2
  rcases e2 with ⟨⟨k1,_⟩,k2⟩|e2|e2
  rotate_left
  · exact close u2 (a1.trans a2) c2 (by omega) e2
  · exact ⟨u2,a1.trans a2,c2,by omega,.inr (.inr e2)⟩
  obtain ⟨u3,a3,c3,d3,e3⟩ := stage' (N := N)
    (A := fun w => Doomed Q P s b q (x w) ∧ Doomed Q P' s' b' (Q-2-q-1) (y w))
    (B := fun w => Doomed Q P s b (q-1) (x w)) (E := R.Done P P' s s') (W := fun w => Struck (x w) q)
    (S := fun w => tx w q)
    (fun w l k => by
      rcases R.left_next b0 l low k.1 (k.2.upto (p := 0)) with a|a
      · rcases R.swap.doom_next b0' l k.2 (fun m i c0 soft => by have := (R.faces l k.1 c0 soft.1 c0.chain.order).1; omega) with c|c
        · exact .inl ⟨a,c⟩
        · exact .inr (.inr c)
      · exact .inr (.inl a))
    (fun w l k => (k.1.see (R.left w l)).imp_right .inr)
    (fun w l k n touch => by
      obtain ⟨m,c0⟩ := k.1.reach n
      have := (R.swap.faces l k.2 c0 touch c0.chain.order).1; omega) (N-u2) u2 (by omega) ⟨k1,k2⟩
  have t3 := R.fallL _ _ _ a3 c3 d3
  have tu : t ≤ u3 := a1.trans (a2.trans a3)
  rcases e3 with ⟨⟨_,k3⟩,k4⟩|e3|e3
  · exact close u3 tu c3 (by omega) (.inr ⟨k4,k3.upto⟩)
  · exact close u3 tu c3 (by omega) (.inl e3)
  · exact ⟨u3,tu,c3,by omega,.inr (.inr e3)⟩

end Duel
end
end Gacs.Paper.SteadyBirth.Erosion
