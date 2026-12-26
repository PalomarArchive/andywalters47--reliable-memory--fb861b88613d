module

public import Cont.Erosion

/-! Two rows which face each other across one gap. A dying cell can join its neighbour across the gap in its last
moment. The neighbour then reads two quiet sides once, so it can lose its mark and start its timers again. This helps
only the side with the higher load, and it costs the other side a cell. So one of two facing edges is always over after
a bounded time. Slots are numbered from the true end of each side, so slots i and Q-2-i touch. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

/-- The cell in slot i has lost its mark. -/
def unmark (a : Row) (i : ℤ) (z : Cell) : Row :=
  ⟨Function.update a.cell i (some ⟨z.lev,false⟩),a.link,a.gave,a.took⟩

/-- A last moment contact at i with a partner whose load is not higher. The partner is in the same row or across. -/
def Soft (Q : ℤ) (a o : Row) (h : ℤ → Prop) (i : ℤ) : Prop :=
  h i ∧ ∃ z w, a.cell i = some z ∧ (a.cell (i+1) = some w ∨ o.cell (Q-2-i) = some w) ∧ w.lev ≤ z.lev

inductive Slip (Q : ℤ) (a o : Row) (h : ℤ → Prop) (d : Row) : Prop
  | none : d = a → Slip Q a o h d
  | at (i z) : Soft Q a o h i → a.cell i = some z → d = unmark a i z → Slip Q a o h d

/-- Two facing records. `tx t i` says that event t kills the partner on the open side of cell i after a last moment
contact. This partner is in the same row, or it is the facing cell. The timers run on over such a contact only when it
is the last event of the run, or for the mark, when it is not soft. -/
structure Duel (Q : ℤ) (M D : ℕ) (x y : ℕ → Row) (tx ty : ℕ → ℤ → Prop) (T : ℕ → ℕ) (N : ℕ) : Prop where
  left : ∀ t ≤ N, Sound Q (x t)
  right : ∀ t ≤ N, Sound Q (y t)
  apart : ∀ t ≤ N, ∀ i j, (x t).cell i ≠ none → (y t).cell j ≠ none → i+j ≤ Q-2
  meetL : ∀ t < N, ∀ i, tx t i → (x t).cell i ≠ none ∧ ¬(x t).link i ∧ ((x t).cell (i+1) ≠ none ∨
    ((y t).cell (Q-2-i) ≠ none ∧ (y (t+1)).cell (Q-2-i) = none))
  meetR : ∀ t < N, ∀ i, ty t i → (y t).cell i ≠ none ∧ ¬(y t).link i ∧ ((y t).cell (i+1) ≠ none ∨
    ((x t).cell (Q-2-i) ≠ none ∧ (x (t+1)).cell (Q-2-i) = none))
  stepL : ∀ t < N, ∃ d, Slip Q (x t) (y t) (tx t) d ∧ Step d (x (t+1))
  stepR : ∀ t < N, ∃ d, Slip Q (y t) (x t) (ty t) d ∧ Step d (y (t+1))
  waitL : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (x w) i ∧
    (w+1 < u → ¬Soft Q (x w) (y w) (tx w) i)) → T u ≤ T t+M
  waitR : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (y w) i ∧
    (w+1 < u → ¬Soft Q (y w) (x w) (ty w) i)) → T u ≤ T t+M
  fallL : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (x w) i ∧ (w+1 < u → ¬tx w i)) → T u ≤ T t+D
  fallR : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (y w) i ∧ (w+1 < u → ¬ty w i)) → T u ≤ T t+D

theorem Duel.swap {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}
    (R : Duel Q M D x y tx ty T N) : Duel Q M D y x ty tx T N :=
  ⟨R.right,R.left,fun t h i j a b => by have := R.apart t h j i b a; omega,R.meetR,R.meetL,R.stepR,R.stepL,
    R.waitR,R.waitL,R.fallR,R.fallL⟩

/-- Go on until the next stage. A bad event ends the run at once. -/
theorem stage' {N : ℕ} {A B E W S : ℕ → Prop} (go : ∀ w < N, A w → A (w+1) ∨ E (w+1))
    (see : ∀ w ≤ N, A w → B w ∨ E w ∨ W w) (bad : ∀ w < N, A w → ¬B w → S w → E (w+1)) (n t : ℕ) (e : t+n = N) (h : A t) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (∀ w, t ≤ w → w < u → W w ∧ (w+1 < u → ¬S w)) ∧ ((A u ∧ B u) ∨ E u ∨ u = N) := by
  induction n generalizing t with
  | zero => exact ⟨t,le_rfl,by omega,fun w a b => by omega,.inr (.inr (by omega))⟩
  | succ n ih =>
    by_cases nb : B t
    · exact ⟨t,le_rfl,by omega,fun w a b => by omega,.inl ⟨h,nb⟩⟩
    rcases (see t (by omega) h).resolve_left nb with b|w0
    · exact ⟨t,le_rfl,by omega,fun w a b => by omega,.inr (.inl b)⟩
    have one (k : E (t+1)) : ∃ u, t ≤ u ∧ u ≤ N ∧ (∀ w, t ≤ w → w < u → W w ∧ (w+1 < u → ¬S w)) ∧
        ((A u ∧ B u) ∨ E u ∨ u = N) :=
      ⟨t+1,by omega,by omega,fun w p q => ⟨by rwa [show w = t by omega],fun q' => by omega⟩,.inr (.inl k)⟩
    by_cases s : S t
    · exact one (bad t (by omega) h nb s)
    rcases go t (by omega) h with k|k
    · obtain ⟨u,a,b,c,d⟩ := ih (t+1) (by omega) k
      refine ⟨u,by omega,b,fun w p q => ?_,d⟩
      by_cases wt : w = t
      · exact wt ▸ ⟨w0,fun _ => s⟩
      · exact c w (by omega) q
    · exact one k

variable {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}

theorem unmark_sound {a : Row} {i : ℤ} {z : Cell} (h : Sound Q a) (on : a.cell i = some z) : Sound Q (unmark a i z) := by
  have same (j : ℤ) : (unmark a i z).cell j ≠ none ↔ a.cell j ≠ none := by
    by_cases e : j = i
    · subst e; simp [unmark,on]
    · simp [unmark,e]
  constructor
  · exact fun j k => h.low j ((same j).mp k)
  · exact fun j k => h.high j ((same j).mp k)
  · exact fun j k => (same j).mpr (h.left j k)
  · exact fun j k => (same (j+1)).mpr (h.right j k)
  · intro j w k
    by_cases e : j = i
    · subst e
      simp only [unmark,Function.update_self,Option.some.injEq] at k
      subst k; exact h.load j z on
    · exact h.load j w (by simpa [unmark,e] using k)

theorem unmark_pieces {a : Row} {i : ℤ} {z : Cell} (on : a.cell i = some z) (h : ℤ) :
    pieces (unmark a i z) h ≤ pieces a h := by
  refine fewer fun j hj => ?_
  rw [mem_starts] at hj ⊢
  refine ⟨hj.1,?_,hj.2.2⟩
  by_cases e : j = i
  · subst e; simp [on]
  · simpa [unmark,e] using hj.2.1

/-- Losing the mark on the outermost cell does not hurt the account of a chain. -/
theorem Held.unmark {P : ℕ} {a : Row} {s b m r : ℤ} {z : Cell} (h : Held Q P a s b m r) (on : a.cell r = some z) :
    Held Q P (unmark a r z) s b m r where
  chain := by
    refine ⟨h.chain.first,h.chain.order,fun i l u => ?_,h.chain.links,h.chain.own,fun i l => ?_⟩
    · obtain ⟨w,p,q⟩ := h.chain.cells i l u
      by_cases e : i = r
      · subst e
        rw [on,Option.some.injEq] at p; subst p
        exact ⟨⟨z.lev,false⟩,by simp [Erosion.unmark],q⟩
      · exact ⟨w,by simpa [Erosion.unmark,e] using p,q⟩
    · simpa [Erosion.unmark,show i ≠ r by omega] using h.chain.beyond i l
  paid := h.paid.imp (fun k => ⟨k.1,(unmark_pieces on _).trans k.2⟩) (fun k => ⟨k.1,(unmark_pieces on _).trans_lt k.2⟩)
  guarded := fun a' b' c w hw => h.guarded a' b' c w (by simpa [Erosion.unmark,show m ≠ r by omega] using hw)

/-- Nor does it hurt to lose a mark behind the chain. -/
theorem Held.unmark_low {P : ℕ} {a : Row} {s b m r i : ℤ} {z : Cell} (h : Held Q P a s b m r) (on : a.cell i = some z)
    (im : i < m) : Held Q P (Erosion.unmark a i z) s b m r where
  chain := by
    have o := h.chain.order
    refine ⟨h.chain.first,h.chain.order,fun j l u => ?_,h.chain.links,h.chain.own,fun j l => ?_⟩
    · simpa [Erosion.unmark,show j ≠ i by omega] using h.chain.cells j l u
    · simpa [Erosion.unmark,show j ≠ i by omega] using h.chain.beyond j l
  paid := h.paid.imp (fun k => ⟨k.1,(unmark_pieces on _).trans k.2⟩) (fun k => ⟨k.1,(unmark_pieces on _).trans_lt k.2⟩)
  guarded := fun a' b' c w hw => h.guarded a' b' c w (by simpa [Erosion.unmark,show m ≠ i by omega] using hw)

theorem Held.tip {P : ℕ} {a : Row} {s b m r : ℤ} (h : Held Q P a s b m r) : a.cell r ≠ none := by
  obtain ⟨z,p,_⟩ := h.chain.cells r h.chain.order le_rfl
  simp [p]

theorem Held.inside {P : ℕ} {a : Row} {s b m r i : ℤ} (h : Held Q P a s b m r) (on : a.cell i ≠ none) : i ≤ r := by
  by_contra q; exact on (h.chain.beyond i (by omega))

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

/-- A last moment contact is at the tip with the facing cell, or behind the chain. -/
theorem touch {t : ℕ} (tN : t < N) {m r i : ℤ} (h : Held Q P (x t) s b m r) (k : tx t i) :
    (i = r ∧ (y t).cell (Q-2-i) ≠ none ∧ (y (t+1)).cell (Q-2-i) = none) ∨ i < m := by
  obtain ⟨on,br,k⟩ := R.meetL t tN i k
  have ir := h.inside on
  rcases k with k|⟨k,dead⟩
  · have := h.inside k
    refine .inr ?_
    by_contra q
    exact br (h.chain.links i (by omega) (by omega))
  · have := R.apart t tN.le r _ h.tip k
    exact .inl ⟨by omega,k,dead⟩

/-- Only high slots can be helped. -/
theorem soft_high {t : ℕ} (tN : t < N) {m r m' r' i : ℤ} (h : Held Q P (x t) s b m r) (h' : Held Q P' (y t) s' b' m' r')
    (k : Soft Q (x t) (y t) (tx t) i) (mi : m ≤ i) : (Q-2)+(s-b)-(s'-b') ≤ 2*i := by
  obtain ⟨touch,z,w,hz,hw,le⟩ := k
  obtain ⟨rfl,k,_⟩ := (R.touch tN h touch).resolve_right (by omega)
  replace hw := hw.resolve_left (by rw [h.chain.beyond _ (by omega)]; simp)
  have a := h'.inside (i := Q-2-i) (by simp [hw])
  have c := R.apart t tN.le i r' h.tip h'.tip
  have e : r' = Q-2-i := by omega
  subst e
  obtain ⟨z',p,q⟩ := h.chain.cells _ h.chain.order le_rfl
  obtain ⟨w',p',q'⟩ := h'.chain.cells _ h'.chain.order le_rfl
  rw [hz,Option.some.injEq] at p; rw [hw,Option.some.injEq] at p'
  subst p p'
  have : (w.lev:ℤ) ≤ z.lev := by exact_mod_cast le
  omega

theorem up_next (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) {p : ℤ} (h : Upto Q P s b p (x t))
    (safe : ∀ m r, Held Q P (x t) s b m r → Soft Q (x t) (y t) (tx t) r → p ≤ r) :
    Upto Q P s b p (x (t+1)) ∨ Over Q P s (x (t+1)) := by
  obtain ⟨d,sl,st⟩ := R.stepL t tN
  cases sl with
  | none e => subst e; exact h.next (R.left t tN.le) b0 st
  | «at» i z soft on e =>
    subst e
    obtain ⟨m,r,k,l⟩ := h
    rcases R.touch tN k soft.1 with ⟨rfl,_⟩|im
    · have := safe m i k soft
      refine Upto.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,i,k.unmark on,fun j w a c jp hw => ?_⟩ st
      exact l j w a c jp (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)
    · refine Upto.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,r,k.unmark_low on im,fun j w a c jp hw => ?_⟩ st
      exact l j w a c jp (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)

theorem doom_next (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) {q : ℤ} (h : Doomed Q P s b q (x t))
    (safe : ∀ m r, Held Q P (x t) s b m r → Soft Q (x t) (y t) (tx t) r → q < r) :
    Doomed Q P s b q (x (t+1)) ∨ Over Q P s (x (t+1)) := by
  obtain ⟨d,sl,st⟩ := R.stepL t tN
  cases sl with
  | none e => subst e; exact h.next (R.left t tN.le) b0 st
  | «at» i z soft on e =>
    subst e
    obtain ⟨m,r,k,l,f⟩ := h
    rcases R.touch tN k soft.1 with ⟨rfl,_⟩|im
    · have := safe m i k soft
      omega
    · refine Doomed.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,r,k.unmark_low on im,l,fun j w a c hw => ?_⟩ st
      exact f j w a c (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)

end Duel

theorem Doomed.upto {P : ℕ} {a : Row} {s b q p : ℤ} (h : Doomed Q P s b q a) : Upto Q P s b p a := by
  obtain ⟨m,r,k,_,l⟩ := h; exact ⟨m,r,k,fun i z a b _ c => l i z a b c⟩

/-- When slot p is not settled, it lies in the chain. -/
theorem Upto.reach {P : ℕ} {a : Row} {s b p : ℤ} (h : Upto Q P s b p a) (n : ¬Upto Q P s b (p+1) a) :
    ∃ m r, Held Q P a s b m r ∧ m ≤ p ∧ p ≤ r := by
  obtain ⟨m,r,k,f⟩ := h
  refine ⟨m,r,k,?_,?_⟩ <;> by_contra q <;> exact n ⟨m,r,k,fun i z a c d => f i z a c (by omega)⟩

theorem Upto.weaken {P : ℕ} {a : Row} {s b p p' : ℤ} (h : Upto Q P s b p a) (l : p' ≤ p) : Upto Q P s b p' a := by
  obtain ⟨m,r,k,f⟩ := h; exact ⟨m,r,k,fun i z a b c d => f i z a b (by omega) d⟩

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

/-- In 44 mark times all cells below c are marked, when no slot below c can be helped. -/
theorem climb (b0 : 0 ≤ b) {B E : ℕ → Prop} (c : ℤ) (bg : ∀ w < N, (∃ p, Upto Q P s b p (x w)) → B w → B (w+1) ∨ E (w+1))
    (safe : ∀ w < N, B w → ∀ m r, Held Q P (x w) s b m r → Soft Q (x w) (y w) (tx w) r → c ≤ r)
    (over : ∀ w, Over Q P s (x w) → E w) {t : ℕ} (tN : t ≤ N) {m r : ℤ} (h : Held Q P (x t) s b m r) (hB : B t) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+(top+1)*M ∧ ((Upto Q P s b c (x u) ∧ B u) ∨ E u ∨ u = N) := by
  have up (n : ℕ) : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+n*M ∧
      ((Upto Q P s b (min (s+n) c) (x u) ∧ B u) ∨ E u ∨ u = N) := by
    induction n with
    | zero =>
      refine ⟨t,le_rfl,tN,by simp,.inl ⟨⟨m,r,h,fun i z l u ip _ => ?_⟩,hB⟩⟩
      have := h.chain.first
      have := ip.trans_le (min_le_left _ _)
      push_cast at this; omega
    | succ n ih =>
      obtain ⟨u,a,c1,d,e⟩ := ih
      have more : T t+n*M ≤ T t+(n+1)*M := by nlinarith
      rcases e with e|e|e
      rotate_left
      · exact ⟨u,a,c1,d.trans more,.inr (.inl e)⟩
      · exact ⟨u,a,c1,d.trans more,.inr (.inr e)⟩
      by_cases big : c ≤ s+n
      · refine ⟨u,a,c1,d.trans more,.inl ⟨?_,e.2⟩⟩
        rw [min_eq_right big] at e
        rw [min_eq_right (by push_cast; omega)]
        exact e.1
      rw [min_eq_left (by omega)] at e
      obtain ⟨v,a',c',d',e'⟩ := stage' (N := N) (A := fun w => Upto Q P s b (s+n) (x w) ∧ B w)
        (B := fun w => Upto Q P s b (s+n+1) (x w)) (E := E) (W := fun w => Waiting (x w) (s+n))
        (S := fun w => Soft Q (x w) (y w) (tx w) (s+n))
        (fun w l k => by
          rcases bg w l ⟨_,k.1⟩ k.2 with b1|b1
          · rcases R.up_next b0 l k.1 (fun m r h soft => by have := safe w l k.2 m r h soft; omega) with b2|b2
            · exact .inl ⟨b2,b1⟩
            · exact .inr (over _ b2)
          · exact .inr b1)
        (fun w l k => (k.1.see (R.left w l)).imp_right .inr)
        (fun w l k n soft => by
          obtain ⟨m,r,h,mp,pr⟩ := k.1.reach n
          rcases R.touch l h soft.1 with ⟨e,_⟩|q
          · have := safe w l k.2 m r h (e ▸ soft); omega
          · omega) (N-u) u (by omega) e
      refine ⟨v,by omega,c',?_,e'.imp_left fun k => ⟨?_,k.1.2⟩⟩
      · have := R.waitL _ _ _ a' c' d'
        nlinarith
      · rw [min_eq_left (by push_cast; omega)]
        push_cast; rw [←add_assoc]; exact k.2
  obtain ⟨u,a,c1,d,e⟩ := up (top+1)
  refine ⟨u,a,c1,d,e.imp_left fun k => ⟨?_,k.2⟩⟩
  obtain ⟨⟨m',r',k,l⟩,_⟩ := k
  refine ⟨m',r',k,fun i z a' b' c' hz => l i z a' b' (lt_min ?_ c') hz⟩
  have := k.chain.short (R.left u c1) b0
  push_cast; omega

end Duel
end
end Gacs.Paper.SteadyBirth.Erosion
