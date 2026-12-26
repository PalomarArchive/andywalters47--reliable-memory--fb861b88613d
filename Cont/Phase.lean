module

public import Cont.Recede

/-! One of two facing edges is over after 221 marks and deaths. So two facing rows last a bounded time. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

theorem sink (b0 : 0 ≤ b) (b0' : 0 ≤ b') {q : ℤ} (low : 2*q < (Q-2)+(s-b)-(s'-b')) (short : q ≤ s+top) {t : ℕ}
    (tN : t ≤ N) (h : R.Low P P' s b s' b' q (Q-2-q) t) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+(top+1)*(2*(M+D)) ∧ (R.Done P P' s s' u ∨ u = N) := by
  have go (n : ℕ) : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+n*(2*(M+D)) ∧
      (R.Low P P' s b s' b' (q-n) (Q-2-(q-n)) u ∨ R.Done P P' s s' u ∨ u = N) := by
    induction n with
    | zero => exact ⟨t,le_rfl,tN,by simp,.inl (by simpa using h)⟩
    | succ n ih =>
      obtain ⟨u,a,c,d,e⟩ := ih
      have more : T t+n*(2*(M+D)) ≤ T t+(n+1)*(2*(M+D)) := by nlinarith
      rcases e with e|e
      · obtain ⟨v,a',c',d',e'⟩ := R.recede b0 b0' (by omega) c e
        refine ⟨v,a.trans a',c',by rw [Nat.succ_mul]; omega,?_⟩
        rw [show q-((n+1:ℕ):ℤ) = q-n-1 by push_cast; ring]
        exact e'
      · exact ⟨u,a,c,d.trans more,.inr e⟩
  obtain ⟨u,a,c,d,e⟩ := go (top+1)
  refine ⟨u,a,c,d,e.resolve_left fun k => ?_⟩
  obtain ⟨⟨m,r,k,l,_⟩,_⟩ := k
  have := k.chain.first; have := k.chain.order
  push_cast at l; omega

/-- A doomed low edge on the left. -/
theorem left_low (b0 : 0 ≤ b) (b0' : 0 ≤ b') {q : ℤ} (low : 2*q < (Q-2)+(s-b)-(s'-b')) {t : ℕ}
    (tN : t ≤ N) (h : Doomed Q P s b q (x t)) (h' : ∃ p, Upto Q P' s' b' p (y t)) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+132*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
  -- The true end of the chain, so that at most 44 slots have to go.
  obtain ⟨m,r,c,rq,f⟩ := h
  have rs := c.chain.short (R.left t tN) b0
  have h : Doomed Q P s b r (x t) := ⟨m,r,c,le_rfl,f⟩
  have low : 2*r < (Q-2)+(s-b)-(s'-b') := by omega
  obtain ⟨_,m',r',c',_⟩ := h'
  obtain ⟨u,a,c1,d,e⟩ := R.swap.climb b0' (B := fun w => Doomed Q P s b r (x w)) (E := R.Done P P' s s') (Q-2-r)
    (fun w l k g => (R.left_next b0 l low g k.choose_spec).imp_right .inl)
    (fun w l g m i c0 soft => (R.faces l g c0 soft.1 c0.chain.order).1) (fun w k => .inr k) tN c' h
  unfold top at *
  rcases e with e|e|e
  · obtain ⟨v,a',c2,d',e'⟩ := R.sink b0 b0' low rs c1 ⟨e.2,e.1⟩
    unfold top at d'
    exact ⟨v,a.trans a',c2,by omega,e'⟩
  · exact ⟨u,a,c1,by omega,.inl e⟩
  · exact ⟨u,a,c1,by omega,.inr e⟩

theorem right_low (b0 : 0 ≤ b) (b0' : 0 ≤ b') {q : ℤ} (low : 2*q < (Q-2)+(s'-b')-(s-b)) {t : ℕ}
    (tN : t ≤ N) (h : Doomed Q P' s' b' q (y t)) (h' : ∃ p, Upto Q P s b p (x t)) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+132*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
  obtain ⟨u,a,c,d,e⟩ := R.swap.left_low b0' b0 low tN h h'
  exact ⟨u,a,c,d,e.imp_left Or.symm⟩

/-- The two edges touch at r, or one of them is doomed below it. -/
theorem split {t : ℕ} (tN : t ≤ N) {r : ℤ} (h : Upto Q P s b r (x t)) (h' : Upto Q P' s' b' (Q-2-r) (y t)) :
    ((x t).cell r ≠ none ∧ (y t).cell (Q-2-r) ≠ none) ∨ Doomed Q P s b (r-1) (x t) ∨
      Doomed Q P' s' b' (Q-2-r-1) (y t) := by
  obtain ⟨m,e,k,f⟩ := h
  obtain ⟨m',e',k',f'⟩ := h'
  have := R.apart t tN e e' k.tip k'.tip
  rcases lt_trichotomy e r with l|l|l
  · exact .inr (.inl ⟨m,e,k,by omega,fun i z a c hz => f i z a c (by omega) hz⟩)
  · rcases (show e' ≤ Q-2-r by omega).lt_or_eq with g|g
    · exact .inr (.inr ⟨m',e',k',by omega,fun i z a c hz => f' i z a c (by omega) hz⟩)
    · exact .inl ⟨l ▸ k.tip,g ▸ k'.tip⟩
  · exact .inr (.inr ⟨m',e',k',by omega,fun i z a c hz => f' i z a c (by omega) hz⟩)

/-- Equal loads face to face. One of the two dies soon, and then its side is doomed. -/
theorem tie (b0 : 0 ≤ b) (b0' : 0 ≤ b') {r : ℤ} (mid : 2*r = (Q-2)+(s-b)-(s'-b')) {t : ℕ} (tN : t ≤ N)
    (h : Upto Q P s b r (x t)) (h' : Upto Q P' s' b' (Q-2-r) (y t)) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+133*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
  let F (w : ℕ) := (Upto Q P s b r (x w) ∧ Upto Q P' s' b' (Q-2-r) (y w)) ∧
    (Doomed Q P s b (r-1) (x w) ∨ Doomed Q P' s' b' (Q-2-r-1) (y w))
  let E (w : ℕ) := R.Done P P' s s' w ∨ F w
  have close (v : ℕ) (tv : t ≤ v) (vN : v ≤ N) (c : T v ≤ T t+(M+D)) (k : E v) :
      ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+133*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
    rcases k with k|⟨⟨k1,k2⟩,k|k⟩
    · exact ⟨v,tv,vN,by omega,.inl k⟩
    · obtain ⟨u,a,c',d,e⟩ := R.left_low b0 b0' (by omega) vN k ⟨_,k2⟩
      exact ⟨u,tv.trans a,c',by omega,e⟩
    · obtain ⟨u,a,c',d,e⟩ := R.right_low b0 b0' (by omega) vN k ⟨_,k1⟩
      exact ⟨u,tv.trans a,c',by omega,e⟩
  let A (w : ℕ) := (Upto Q P s b r (x w) ∧ Upto Q P' s' b' (Q-2-r) (y w)) ∧
    (x w).cell r ≠ none ∧ (y w).cell (Q-2-r) ≠ none
  have both {w : ℕ} (l : w < N) (k1 : Upto Q P s b r (x w)) (k2 : Upto Q P' s' b' (Q-2-r) (y w)) :
      (Upto Q P s b r (x (w+1)) ∧ Upto Q P' s' b' (Q-2-r) (y (w+1))) ∨ R.Done P P' s s' (w+1) := by
    have safe1 : ∀ m i, Held Q P (x w) s b m i → Soft Q (x w) (y w) (tx w) i → r ≤ i := fun m i k soft => by
      obtain ⟨m',e',k',_⟩ := k2
      have := R.soft_high l k k' soft k.chain.order; omega
    have safe2 : ∀ m i, Held Q P' (y w) s' b' m i → Soft Q (y w) (x w) (ty w) i → Q-2-r ≤ i := fun m i k' soft => by
      obtain ⟨m,e,k,_⟩ := k1
      have := R.swap.soft_high l k' k soft k'.chain.order; omega
    rcases R.up_next b0 l k1 safe1 with a|a
    · rcases R.swap.up_next b0' l k2 safe2 with c|c
      · exact .inl ⟨a,c⟩
      · exact .inr (.inr c)
    · exact .inr (.inl a)
  have go {w : ℕ} (l : w < N) (k : A w) : A (w+1) ∨ E (w+1) := by
    rcases both l k.1.1 k.1.2 with a|a
    · rcases R.split l a.1 a.2 with c|c
      · exact .inl ⟨a,c⟩
      · exact .inr (.inr ⟨a,c⟩)
    · exact .inr (.inl a)
  have hit {w : ℕ} (l : w < N) (k : A w) (touch : tx w r) : E (w+1) := by
    rcases go l k with a|a
    · obtain ⟨_,_,c|c⟩ := R.meetL w l r touch
      · obtain ⟨m,e,k1,_⟩ := k.1.1
        have := k1.inside c
        have := R.apart w l.le e _ k1.tip k.2.2
        omega
      · exact absurd c.2 a.2.2
    · exact a
  rcases R.split tN h h' with here|out
  rotate_left
  · exact close t le_rfl tN (by omega) (.inr ⟨⟨h,h'⟩,out⟩)
  obtain ⟨u1,a1,c1,d1,e1⟩ := stage' (N := N) (A := A) (B := fun w => Upto Q P s b (r+1) (x w)) (E := E)
    (W := fun w => Waiting (x w) r) (S := fun w => Soft Q (x w) (y w) (tx w) r) (fun w l k => go l k)
    (fun w l k => (k.1.1.see (R.left w l)).imp_right .inr) (fun w l k _ soft => hit l k soft.1) (N-t) t (by omega)
    ⟨⟨h,h'⟩,here⟩
  have t1 := R.waitL _ _ _ a1 c1 d1
  rcases e1 with ⟨k1,k2⟩|e1|e1
  rotate_left
  · exact close u1 a1 c1 (by omega) e1
  · exact ⟨u1,a1,c1,by omega,.inr e1⟩
  obtain ⟨u2,a2,c2,d2,e2⟩ := stage' (N := N) (A := fun w => A w ∧ Upto Q P s b (r+1) (x w)) (B := fun _ => False)
    (E := E) (W := fun w => Struck (x w) r) (S := fun w => tx w r)
    (fun w l k => by
      by_cases touch : tx w r
      · exact .inr (hit l k.1 touch)
      rcases go l k.1 with a|a
      · rcases R.up_next b0 l k.2 (fun m i k' soft => by
          have := k'.inside k.1.2.1
          have := R.apart w l.le i _ k'.tip k.1.2.2
          exact absurd (show tx w r from by rw [show r = i by omega]; exact soft.1) touch) with c|c
        · exact .inl ⟨a,c⟩
        · exact .inr (.inl (.inl c))
      · exact .inr a)
    (fun w l k => by
      obtain ⟨m,e,k',f⟩ := k.2
      have := k'.inside k.1.2.1
      have := R.apart w l e _ k'.tip k.1.2.2
      obtain rfl : e = r := by omega
      obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp k.1.2.1
      exact .inr (.inr ⟨z,hz,f _ z k'.chain.order le_rfl (by omega) hz,k'.chain.open_end (R.left w l)⟩))
    (fun w l k _ touch => hit l k.1 touch) (N-u1) u1 (by omega) ⟨k1,k2⟩
  have t2 := R.fallL _ _ _ a2 c2 d2
  rcases e2 with ⟨_,k⟩|e2|e2
  · exact k.elim
  · exact close u2 (a1.trans a2) c2 (by omega) e2
  · exact ⟨u2,a1.trans a2,c2,by omega,.inr e2⟩

/-- **One of two facing edges is over after 221 marks and deaths.** -/
theorem phase (b0 : 0 ≤ b) (b0' : 0 ≤ b') {t : ℕ} (tN : t ≤ N) {m r m' r' : ℤ} (h : Held Q P (x t) s b m r)
    (h' : Held Q P' (y t) s' b' m' r') :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
  obtain ⟨u1,a1,c1,d1,e1⟩ := R.climb b0 (B := fun w => ∃ p, Upto Q P' s' b' p (y w)) (E := R.Done P P' s s')
    (((Q-2)+(s-b)-(s'-b')+1)/2)
    (fun w l _ g => by
      obtain ⟨p,g⟩ := g
      rcases R.swap.up_next b0' l (g.weaken (min_le_left p (-1))) (fun m i k' _ => by
        have := (R.right w l.le).low _ k'.tip
        have := min_le_right p (-1); omega) with a|a
      · exact .inl ⟨_,a⟩
      · exact .inr (.inr a))
    (fun w l g m i k soft => by
      obtain ⟨_,_,_,g,_⟩ := g
      have := R.soft_high l k g soft k.chain.order; omega)
    (fun w k => .inl k) tN h ⟨s',m',r',h',fun i z a _ c _ => by have := h'.chain.first; omega⟩
  unfold top at d1
  rcases e1 with ⟨k1,p,k2⟩|e1|e1
  rotate_left
  · exact ⟨u1,a1,c1,by omega,.inl e1⟩
  · exact ⟨u1,a1,c1,by omega,.inr e1⟩
  obtain ⟨m2,r2,g2,_⟩ := k2
  obtain ⟨u2,a2,c2,d2,e2⟩ := R.swap.climb b0' (B := fun w => Upto Q P s b (((Q-2)+(s-b)-(s'-b')+1)/2) (x w))
    (E := R.Done P P' s s') (((Q-2)+(s'-b')-(s-b)+1)/2)
    (fun w l k g => (R.up_next b0 l g (fun m i g soft => by
      obtain ⟨_,_,_,k,_⟩ := k
      have := R.soft_high l g k soft g.chain.order; omega)).imp_right .inl)
    (fun w l g m i k soft => by
      obtain ⟨_,_,g,_⟩ := g
      have := R.swap.soft_high l k g soft k.chain.order; omega)
    (fun w k => .inr k) c1 g2 k1
  unfold top at d2
  have done {n : ℕ} (nk : n ≤ 133) (k : ∃ u, u2 ≤ u ∧ u ≤ N ∧ T u ≤ T u2+n*(M+D) ∧ (R.Done P P' s s' u ∨ u = N)) :
      ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
    obtain ⟨u,a,c,d,e⟩ := k
    have := Nat.mul_le_mul_right (M+D) nk
    exact ⟨u,a1.trans (a2.trans a),c,by omega,e⟩
  rcases e2 with ⟨k3,k4⟩|e2|e2
  rotate_left
  · exact ⟨u2,a1.trans a2,c2,by omega,.inl e2⟩
  · exact ⟨u2,a1.trans a2,c2,by omega,.inr e2⟩
  obtain ⟨m3,r3,g3,f3⟩ := k3
  obtain ⟨m4,r4,g4,f4⟩ := k4
  have sum := R.apart u2 c2 r4 r3 g4.tip g3.tip
  by_cases l1 : 2*r4 < (Q-2)+(s-b)-(s'-b')
  · exact done (by norm_num) (R.left_low b0 b0' l1 c2 ⟨m4,r4,g4,le_rfl,fun i z a c hz => f4 i z a c (by omega) hz⟩
      ⟨_,m3,r3,g3,f3⟩)
  by_cases l2 : 2*r3 < (Q-2)+(s'-b')-(s-b)
  · exact done (by norm_num) (R.right_low b0 b0' l2 c2 ⟨m3,r3,g3,le_rfl,fun i z a c hz => f3 i z a c (by omega) hz⟩
      ⟨_,m4,r4,g4,f4⟩)
  exact done le_rfl (R.tie b0 b0' (r := r4) (by omega) c2 ⟨m4,r4,g4,fun i z a c d hz => f4 i z a c (by omega) hz⟩
    ⟨m3,r3,g3,fun i z a c d hz => f3 i z a c (by omega) hz⟩)

end Duel
end
end Gacs.Paper.SteadyBirth.Erosion
