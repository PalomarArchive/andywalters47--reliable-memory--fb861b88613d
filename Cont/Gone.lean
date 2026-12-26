module

public import Cont.Phase

/-! Two facing rows are both empty after a fixed time. Each side has an account of 44 per piece plus its edge. A chain
which is over lowers one account. The other side keeps its own, since its chain goes on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}

def Empty (a : Row) : Prop := ∀ i, a.cell i = none

/-- A chain in progress with account n. -/
def Kept (Q : ℤ) (n : ℕ) (a : Row) : Prop :=
  ∃ P s b, 0 ≤ b ∧ 0 ≤ s ∧ (∃ m r, Held Q P a s b m r) ∧ (top+1:ℤ)*P+s+1 ≤ n

theorem Kept.le {n k : ℕ} {a : Row} (h : Kept Q n a) (l : n ≤ k) : Kept Q k a := by
  obtain ⟨P,s,b,b0,s0,hh,c⟩ := h
  exact ⟨P,s,b,b0,s0,hh,c.trans (by exact_mod_cast l)⟩

/-- Start a new chain at the present edge. -/
theorem renew {a : Row} (sa : Sound Q a) {n : ℕ} {e : ℤ} (clear : ∀ i, e ≤ i → a.cell i = none)
    (c : (top+1:ℤ)*pieces a Q+e ≤ n) : Empty a ∨ Kept Q n a := by
  by_cases alive : ∃ i, a.cell i ≠ none
  · obtain ⟨s,on,most⟩ := last_cell (p := fun i => a.cell i ≠ none) (e := e)
      (fun i on => by by_contra q; exact on (clear i (by omega))) alive
    have se : s < e := by by_contra q; exact on (clear s (by omega))
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp on
    refine .inr ⟨pieces a Q,s,z.lev,by positivity,sa.low s on,⟨s,s,⟨⟨le_rfl,le_rfl,fun i a' b => ?_,fun i a b => by omega,
      fun i a b => by omega,fun i a' => ?_⟩,.inl ⟨rfl,le_rfl⟩,fun q => by omega⟩⟩,by omega⟩
    · obtain rfl : i = s := by omega
      exact ⟨z,hz,by simp⟩
    · by_contra q; have := most i q; omega
  · exact .inl fun i => by_contra fun q => alive ⟨i,q⟩

theorem Over.renew {a : Row} (sa : Sound Q a) {P n : ℕ} {s : ℤ} (h : Over Q P s a)
    (c : (top+1:ℤ)*P+s+1 ≤ n+1) : Empty a ∨ Kept Q n a := by
  obtain ⟨e,clear,_,l,d⟩ := h
  refine Erosion.renew sa clear ?_
  rcases d with ⟨rfl,d⟩|d
  · have : (pieces a Q:ℤ) ≤ P := by exact_mod_cast d
    unfold top at *; push_cast at *; omega
  · have : (pieces a Q:ℤ)+1 ≤ P := by exact_mod_cast d
    unfold top at *; push_cast at *; omega

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

theorem stay_empty {t : ℕ} (tN : t < N) (h : Empty (x t)) : Empty (x (t+1)) := by
  obtain ⟨d,sl,st⟩ := R.stepL t tN
  cases sl with
  | none e => subst e; exact empty_next h st
  | «at» i z _ on _ => rw [h i] at on; cases on

theorem stay_empty' {t u : ℕ} (tu : t ≤ u) (uN : u ≤ N) (h : Empty (x t)) : Empty (x u) := by
  induction u, tu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact R.stay_empty (by omega) (ih (by omega))

theorem held_next (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) (h : ∃ m r, Held Q P (x t) s b m r) :
    (∃ m r, Held Q P (x (t+1)) s b m r) ∨ Over Q P s (x (t+1)) := by
  obtain ⟨m,r,h⟩ := h
  have u : Upto Q P s b s (x t) := ⟨m,r,h,fun i z a _ c _ => by have := h.chain.first; omega⟩
  refine (R.up_next b0 tN u fun m r c _ => c.chain.first.trans c.chain.order).imp_left ?_
  rintro ⟨m,r,h,_⟩; exact ⟨m,r,h⟩

/-- No facing cell. All slots get marked. -/
theorem alone (b0 : 0 ≤ b) {t : ℕ} (tN : t ≤ N) {m r : ℤ} (h : Held Q P (x t) s b m r) (void : Empty (y t)) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (Over Q P s (x u) ∨ u = N) := by
  obtain ⟨u,a,c,d,e⟩ := R.climb b0 (B := fun w => Empty (y w)) (E := fun w => Over Q P s (x w)) (s+top+1)
    (fun w l _ g => .inl (R.swap.stay_empty l g))
    (fun w l g m r k soft => by
      obtain ⟨_,on,_⟩ := (R.touch l k soft.1).resolve_right (by have := k.chain.order; omega)
      exact absurd (g _) on)
    (fun w k => k) tN h void
  have go (n : ℕ) : ∃ v, t ≤ v ∧ v ≤ N ∧ T v ≤ T u+n*D ∧
      ((Doomed Q P s b (s+top-n) (x v) ∧ Empty (y v)) ∨ Over Q P s (x v) ∨ v = N) := by
    induction n with
    | zero =>
      refine ⟨u,a,c,by simp,e.imp_left fun k => ⟨?_,k.2⟩⟩
      obtain ⟨m,r,k,f⟩ := k.1
      have := k.chain.short (R.left u c) b0
      exact ⟨m,r,k,by push_cast; omega,fun i z a c hz => f i z a c (by omega) hz⟩
    | succ n ih =>
      obtain ⟨v,a1,c1,d1,e1⟩ := ih
      have more : T u+n*D ≤ T u+(n+1)*D := by nlinarith
      rcases e1 with e1|e1
      rotate_left
      · exact ⟨v,a1,c1,d1.trans more,.inr e1⟩
      obtain ⟨w,a2,c2,d2,e2⟩ := stage' (N := N) (A := fun w => Doomed Q P s b (s+top-n) (x w) ∧ Empty (y w))
        (B := fun w => Doomed Q P s b (s+top-n-1) (x w)) (E := fun w => Over Q P s (x w))
        (W := fun w => Struck (x w) (s+top-n)) (S := fun w => tx w (s+top-n))
        (fun w l k => (R.doom_next b0 l k.1 (fun m r c soft => by
          obtain ⟨_,on,_⟩ := (R.touch l c soft.1).resolve_right (by have := c.chain.order; omega)
          exact absurd (k.2 _) on)).imp_left fun q => ⟨q,R.swap.stay_empty l k.2⟩)
        (fun w l k => (k.1.see (R.left w l)).imp_right .inr)
        (fun w l k n touch => by
          obtain ⟨m,c0⟩ := k.1.reach n
          obtain ⟨_,on,_⟩ := (R.touch l c0 touch).resolve_right (by have := c0.chain.order; omega)
          exact absurd (k.2 _) on) (N-v) v (by omega) e1
      have := R.fallL _ _ _ a2 c2 d2
      refine ⟨w,a1.trans a2,c2,by rw [Nat.succ_mul]; omega,e2.imp_left fun k => ⟨?_,k.1.2⟩⟩
      rw [show s+top-((n+1:ℕ):ℤ) = s+top-n-1 by push_cast; ring]
      exact k.2
  obtain ⟨v,a1,c1,d1,e1⟩ := go (top+1)
  refine ⟨v,a1,c1,?_,e1.resolve_left fun k => ?_⟩
  · unfold top at *; omega
  · obtain ⟨⟨m,r,k,l,_⟩,_⟩ := k
    have := k.chain.first; have := k.chain.order
    push_cast at l; omega

/-- One round lowers the total account. -/
theorem round (mono : Monotone T) {t : ℕ} (tN : t ≤ N) {n k : ℕ} (hx : Empty (x t) ∨ Kept Q n (x t))
    (hy : Empty (y t) ∨ Kept Q k (y t)) (some' : ¬(Empty (x t) ∧ Empty (y t))) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (u = N ∨ ∃ n' k', n'+k'+1 ≤ n+k ∧
      (Empty (x u) ∨ Kept Q n' (x u)) ∧ (Empty (y u) ∨ Kept Q k' (y u))) := by
  -- One side only.
  have single {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} (R : Duel Q M D x y tx ty T N) {n : ℕ} (hx : Kept Q n (x t))
      (hy : Empty (y t)) : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (u = N ∨ ∃ n', n'+1 ≤ n ∧
        (Empty (x u) ∨ Kept Q n' (x u)) ∧ Empty (y u)) := by
    obtain ⟨P,s,b,b0,s0,⟨m,r,h⟩,c⟩ := hx
    obtain ⟨u,a,c1,d,e⟩ := R.alone b0 tN h hy
    refine ⟨u,a,c1,d,e.symm.imp_right fun o => ⟨n-1,?_,?_,R.swap.stay_empty' a c1 hy⟩⟩
    · have : (0:ℤ) ≤ (top+1:ℤ)*P := by positivity
      omega
    · have : (0:ℤ) ≤ (top+1:ℤ)*P := by positivity
      exact o.renew (R.left u c1) (by omega)
  rcases hx with hx|hx
  · obtain ⟨u,a,c,d,e⟩ := single R.swap (hy.resolve_left fun q => some' ⟨hx,q⟩) hx
    refine ⟨u,a,c,d,e.imp_right ?_⟩
    rintro ⟨n',l,p,q⟩; exact ⟨0,n',by omega,.inl q,p⟩
  rcases hy with hy|hy
  · obtain ⟨u,a,c,d,e⟩ := single R hx hy
    refine ⟨u,a,c,d,e.imp_right ?_⟩
    rintro ⟨n',l,p,q⟩; exact ⟨n',0,by omega,p,.inl q⟩
  obtain ⟨P,s,b,b0,s0,h,c⟩ := hx
  obtain ⟨P',s',b',b0',s0',h',c'⟩ := hy
  have pos : (0:ℤ) ≤ (top+1:ℤ)*P := by positivity
  have pos' : (0:ℤ) ≤ (top+1:ℤ)*P' := by positivity
  obtain ⟨u,a,c1,d,e⟩ : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+221*(M+D) ∧ (R.Done P P' s s' u ∨ u = N) := by
    obtain ⟨m,r,h⟩ := h; obtain ⟨m',r',h'⟩ := h'
    exact R.phase b0 b0' tN h h'
  by_cases uN : u = N
  · exact ⟨u,a,c1,d,.inl uN⟩
  have ex : ∃ v, t ≤ v ∧ R.Done P P' s s' v := ⟨u,a,e.resolve_right uN⟩
  obtain ⟨tv,dv⟩ := Nat.find_spec ex
  have before : ∀ w, t ≤ w → w < Nat.find ex → ¬R.Done P P' s s' w := fun w p q k => Nat.find_min ex q ⟨p,k⟩
  have vu : Nat.find ex ≤ u := Nat.find_min' ex ⟨a,e.resolve_right uN⟩
  generalize Nat.find ex = v at *
  have both (w : ℕ) (tw : t ≤ w) : w ≤ v → ((∃ m r, Held Q P (x w) s b m r) ∨ Over Q P s (x w)) ∧
      ((∃ m r, Held Q P' (y w) s' b' m r) ∨ Over Q P' s' (y w)) := by
    induction w, tw using Nat.le_induction with
    | base => exact fun _ => ⟨.inl h,.inl h'⟩
    | succ w tw ih =>
      intro l
      obtain ⟨p,q⟩ := ih (by omega)
      have no := before w tw (by omega)
      exact ⟨R.held_next b0 (by omega) (p.resolve_right fun k => no (.inl k)),
        R.swap.held_next b0' (by omega) (q.resolve_right fun k => no (.inr k))⟩
  obtain ⟨p,q⟩ := both v tv le_rfl
  have vN := vu.trans c1
  refine ⟨v,tv,vN,(mono vu).trans d,.inr ?_⟩
  have left (o : Over Q P s (x v)) := o.renew (R.left v vN) (n := n-1) (by omega)
  have right (o : Over Q P' s' (y v)) := o.renew (R.right v vN) (n := k-1) (by omega)
  rcases dv with o|o
  · refine ⟨n-1,k,by omega,left o,?_⟩
    rcases q with q|q
    · exact .inr ⟨P',s',b',b0',s0',q,c'⟩
    · exact (right q).imp_right fun h => h.le (by omega)
  · refine ⟨n,k-1,by omega,?_,right o⟩
    rcases p with p|p
    · exact .inr ⟨P,s,b,b0,s0,p,c⟩
    · exact (left p).imp_right fun h => h.le (by omega)

/-- **After a fixed time nothing is left on either side.** -/
theorem gone (mono : Monotone T) (late : T 0+(2*((top+2)*Q.toNat))*(221*(M+D)) < T N) :
    Empty (x N) ∧ Empty (y N) := by
  have main (n : ℕ) : ∀ t ≤ N, ∀ a b : ℕ, a+b ≤ n → (Empty (x t) ∨ Kept Q a (x t)) → (Empty (y t) ∨ Kept Q b (y t)) →
      T N ≤ T t+n*(221*(M+D)) ∨ (Empty (x N) ∧ Empty (y N)) := by
    induction n with
    | zero =>
      intro t tN a b l hx hy
      have no {k : ℕ} {a : Row} (k0 : k = 0) (h : Kept Q k a) : False := by
        obtain ⟨P,s,_,_,s0,_,c⟩ := h
        have : (0:ℤ) ≤ (top+1:ℤ)*P := by positivity
        omega
      exact .inr ⟨R.stay_empty' tN le_rfl (hx.resolve_right (no (by omega))),
        R.swap.stay_empty' tN le_rfl (hy.resolve_right (no (by omega)))⟩
    | succ n ih =>
      intro t tN a b l hx hy
      by_cases void : Empty (x t) ∧ Empty (y t)
      · exact .inr ⟨R.stay_empty' tN le_rfl void.1,R.swap.stay_empty' tN le_rfl void.2⟩
      obtain ⟨u,_,uN,d,e⟩ := R.round mono tN hx hy void
      rcases e with rfl|⟨a',b',l',hx,hy⟩
      · exact .inl (d.trans (by nlinarith [Nat.zero_le (n*(221*(M+D)))]))
      · exact (ih u uN a' b' (by omega) hx hy).imp_left fun k => k.trans (by nlinarith)
  have start {a : Row} (sa : Sound Q a) : Empty a ∨ Kept Q ((top+2)*Q.toNat) a := by
    refine renew sa (e := Q) (fun i qi => by by_contra on; have := sa.high i on; omega) ?_
    have few : pieces a Q ≤ Q.toNat := by
      have := Finset.card_filter_le (Finset.Ico 0 Q) (fun i => a.cell i ≠ none ∧ ¬a.link (i-1))
      simpa [pieces,starts] using this
    have few : (pieces a Q:ℤ) ≤ Q.toNat := by exact_mod_cast few
    have := Int.self_le_toNat Q
    unfold top; push_cast; omega
  refine (main _ 0 (by omega) _ _ le_rfl (start (R.left 0 (by omega))) (start (R.right 0 (by omega)))).resolve_left ?_
  rw [← two_mul]
  exact not_le.mpr late

end Duel
end
end Gacs.Paper.SteadyBirth.Erosion
