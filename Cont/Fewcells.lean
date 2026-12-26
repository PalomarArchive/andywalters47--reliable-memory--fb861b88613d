module

public import Cont.Struck2

/-! **A row with few cells does not close.** Two gaps lie beside a cluster of w cells, one on each side, and their accounts have together
the width Q + w. So one of them has at most half of it, and a gap closes only on nearly full accounts (`Base.closes`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

section dates
variable {Q : ℤ} {M D N K : ℕ} {F : ℕ → Field}

/-- **The price of a closing**, with given accounts at one gap of the first date. As the second part of `dates_short`. -/
theorem dates_closes {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label)) (N0 : 0 < N) (some' : 0 < M+2+(D+2))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2.1 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N)
    (few : ((List.range N).map fun n => oddities (l n)).sum ≤ K)
    (torn : ∀ n < N, ¬Full Q (F n) ∧ ¬Bare (F n)) {g : ℕ} (small : gaps Q (F 0) ≤ g) {i : ℤ} {n k' : ℕ} (i0 : 0 ≤ i)
    (iQ : i < Q-1) (br : ¬(F 0).link i) (x : Side Q n (part (F 0) i)) (y : Side Q k' (part ((F 0).flip Q) (Q-2-i)))
    (fu : Full Q (F N)) (ba : ¬Bare (F N)) :
    N+Q.toNat*(221*(M+2+(D+2))) ≤ (n+k'+90*g+90+360*K)*(221*(M+2+(D+2)))+1 := by
  obtain ⟨f,e,T,k,st,f0,fk,mono,tick,T0,TN,cr,cl,at',od⟩ := joined l path ne bendR hitR bendL hitL right left
  have neat (t : ℕ) (h : t ≤ k) : Neat Q (f t) := by
    rcases h.lt_or_eq with q|q
    · exact (st t q).1
    · obtain ⟨t',a,b,c⟩ := at' N le_rfl
      have k0 : 0 < k := by
        by_contra! g
        obtain rfl : k = 0 := by omega
        have := T0 N0; omega
      have := (st (t-1) (by omega)).2.1
      rwa [show t-1+1 = t by omega] at this
  have B : Base Q (M+2) (D+2) f (fun w => (e w).1) (fun w => (e w).2.1) T k :=
    ⟨fun t h => (neat t h).1,fun t h => (neat t h).2,cr,cl⟩
  have keep {P : Field → Prop} (ha : ∀ s < k, P (f s) → P (f (s+1))) {t s : ℕ} (ts : t ≤ s) (sk : s ≤ k) (h : P (f t)) : P (f s) := by
    induction s, ts using Nat.le_induction with
    | base => exact h
    | succ s ts ih => exact ha s (by omega) (ih (by omega))
  have kF (s) (h : s < k) (q : Full Q (f s)) : Full Q (f (s+1)) := by
    rcases (st s h).2.2 with ⟨_,ac⟩|⟨_,_,a,_⟩
    · exact ac.full (neat s h.le).1 (neat _ h).1 q
    · exact absurd q a
  have kB (s) (h : s < k) (q : Bare (f s)) : Bare (f (s+1)) := by
    rcases (st s h).2.2 with ⟨_,ac⟩|⟨_,_,_,a⟩
    · exact ac.bare q
    · exact absurd q a
  obtain ⟨t1,t1k,ft,Tt⟩ := at' (N-1) (by omega)
  have two (t : ℕ) (h : ¬Full Q (f t) ∧ ¬Bare (f t)) : (∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬(f t).link i) ∧ ∃ i, (f t).cell i ≠ none := by
    unfold Full Bare at h; push Not at h; exact h
  have low (t : ℕ) (h : t ≤ t1) : ¬Full Q (f t) ∧ ¬Bare (f t) := by
    have := torn (N-1) (by omega)
    rw [← ft] at this
    exact ⟨fun q => this.1 (keep kF h t1k q),fun q => this.2 (keep kB h t1k q)⟩
  have actE : ∀ t < k, ¬(e t).2.2 → Act Q (f t) (f (t+1)) (e t).1 (e t).2.1 :=
    fun t h no => ((st t h).2.2.resolve_right fun q => no q.1).2
  have oddE : ∀ t < k, (e t).2.2 → Odd Q (f t) (f (t+1)) :=
    fun t h yes => ((st t h).2.2.resolve_left fun q => q.1 yes).2.1
  have pre {s : ℕ} (sk : s ≤ k) : odds (fun w => (e w).2.2) 0 s ≤ K := by
    refine le_trans (Finset.card_le_card fun m hm => ?_) (od.trans_le few)
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hm
    have x := Finset.mem_range.mp x
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),y⟩
  have base {s : ℕ} (sk : s ≤ k) : Base Q (M+2) (D+2) f (fun w => (e w).1) (fun w => (e w).2.1) T s := by
    simpa using B.shift (s := 0) (n := s) (by omega)
  rw [← f0] at br x y
  have gs : (gaps Q (f 0)).toNat ≤ g := by rw [f0]; omega
  have T00 := T0 N0
  rw [← fk] at fu ba
  have ex : ∃ t, Full Q (f t) := ⟨k,fu⟩
  have t0k : Nat.find ex ≤ k := Nat.find_min' ex fu
  have t10 : t1 < Nat.find ex := by
    by_contra! q
    exact (low _ q).1 (Nat.find_spec ex)
  have main := (base t0k).closes (o := fun w => (e w).2.2) mono (fun t h => tick t (by omega)) some'
    (fun t h => actE t (by omega)) (fun t h => oddE t (by omega))
    (fun t h => two t ⟨Nat.find_min ex h,fun q => ba (keep kB (by omega) le_rfl q)⟩) (Nat.find_spec ex) (Nat.find ex) 0
    (by omega) (by omega) i i0 iQ br n k' x y
  have late := mono t10.le
  have := Nat.mul_le_mul_right (221*(M+2+(D+2))) (show n+k'+90*(gaps Q (f 0)).toNat+90+360*odds (fun w => (e w).2.2) 0 (Nat.find ex) ≤
    n+k'+90*g+90+360*K by have := pre t0k; omega)
  omega

end dates

/-- **A small account beside a small cluster.** -/
theorem few_accounts {Q : ℤ} {a : Field} (td : Tidy Q a) (ld : ∀ i z, a.cell i = some z → z.lev ≤ top) {c : ℤ} {w : ℕ} (c0 : 0 ≤ c)
    (cQ : c+w ≤ Q) (w1 : 1 ≤ w) (wQ : (w:ℤ)+2 ≤ Q) (few : ∀ i, a.cell i ≠ none → c ≤ i ∧ i < c+w) :
    ∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬a.link i ∧ ∃ n k : ℕ, Side Q n (part a i) ∧ Side Q k (part (a.flip Q) (Q-2-i)) ∧
      2*(n+k:ℤ) ≤ 88*mass Q a+Q+w := by
  rcases le_or_gt (2*(c+w)) (Q+w) with h|h
  · have br : ¬a.link (c+w-1) := fun q => by have := few _ (td.right _ q); omega
    have s := split_mass td ld br
    refine ⟨c+w-1,by omega,by omega,br,44*pieces (part a (c+w-1)) Q+(c+w).toNat,44*pieces (part (a.flip Q) (Q-2-(c+w-1))) Q,
      renew (left_sound td ld) (e := c+w) (fun m q => ?_) ?_,renew (right_sound td ld) (e := 0) (fun m q => ?_) ?_,?_⟩
    · by_contra on; have := (part_on.mp on).1; omega
    · unfold top; push_cast; omega
    · by_contra on
      obtain ⟨u,v⟩ := part_on.mp on
      have := few (Q-1-m) (by simpa [Field.flip] using v)
      omega
    · unfold top; push_cast; omega
    · push_cast; omega
  · have br : ¬a.link (c-1) := fun q => by have := few _ (td.left _ q); omega
    have s := split_mass td ld br
    refine ⟨c-1,by omega,by omega,br,44*pieces (part a (c-1)) Q,44*pieces (part (a.flip Q) (Q-2-(c-1))) Q+(Q-c).toNat,
      renew (left_sound td ld) (e := 0) (fun m q => ?_) ?_,renew (right_sound td ld) (e := Q-c) (fun m q => ?_) ?_,?_⟩
    · by_contra on
      obtain ⟨u,v⟩ := part_on.mp on
      have := few m v
      omega
    · unfold top; push_cast; omega
    · by_contra on; have := (part_on.mp on).1; omega
    · unfold top; push_cast; omega
    · push_cast; omega

/-- A cluster of w cells has at most w + 2 in the gap count and mass at most w. -/
theorem few_gaps {Q : ℤ} {a : Field} {c : ℤ} {w : ℕ} (few : ∀ i, a.cell i ≠ none → c ≤ i ∧ i < c+w) :
    gaps Q a ≤ w+2 ∧ mass Q a ≤ w := by
  have c1 : (cells Q a).card ≤ w := by
    have : cells Q a ⊆ Finset.Ico c (c+w) := fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr (few i this)
    simpa using Finset.card_le_card this
  have e : ends Q a ≤ 2 := by unfold ends; split <;> split <;> omega
  unfold mass gaps
  constructor <;> omega

namespace Life
variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N}

/-- **A row with few cells becomes empty.** -/
theorem few_empty (q2 : 2 ≤ Q) {P B b V S w : ℕ} {c : ℤ} (hV : V = 221*(M+4*H+2+(D+4*H+2))) (s : 4*H ≤ S) (SN : S+B ≤ N)
    (p0 : 0 < P) (gap : ∀ x v v', 0 < v → v' ≤ N → l.ret x v → l.ret x v' → v < v' → v+P ≤ v')
    (few' : B+2*H+1 ≤ b*P) (late' : (Q.toNat+price (w+2) (12*b))*V+1 < B) (c0 : 0 ≤ c) (cQ : c+w ≤ Q) (w1 : 1 ≤ w)
    (big : 270*(w:ℤ)+544+8640*b < Q) (few : ∀ i, l.here S i → c ≤ i ∧ i < c+w) :
    ∃ k, k ≤ B ∧ ∀ i, ¬l.here (S+k) i := by
  have po := l.pos; have wi := l.wide
  have fewF : ∀ i, (l.row S).field.cell i ≠ none → c ≤ i ∧ i < c+w := fun i h => few i (by
    by_contra q; exact h (Shape.cell_none.mpr q))
  obtain ⟨gg,mm⟩ := few_gaps (Q := Q) fewF
  have odd {J q : ℕ} (JN : S+J ≤ N) (h : J+2*H+1 ≤ q*P) : l.oddsum S J ≤ 12*q := by
    let R (x : Bool) := (Finset.Icc (S-2*H) (S+J)).filter (l.ret x)
    have mem {x v} (h : v ∈ R x) : S-2*H ≤ v ∧ v ≤ S+J ∧ l.ret x v := by
      have := Finset.mem_filter.mp h
      have q := Finset.mem_Icc.mp this.1
      exact ⟨q.1,q.2,this.2⟩
    have c (x) : (R x).card ≤ q := spaced_card (A := S-2*H) p0
      (fun a ha b hb lt => gap x a b (by have := (mem ha).1; omega) (by have := (mem hb).2.1; omega) (mem ha).2.2 (mem hb).2.2 lt)
      (fun a ha => (mem ha).1) fun a ha => by have := (mem ha).2.1; omega
    have := oddsum_le (l := l) (S := S) (K := J) (R := R) fun x v a _ c =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,c⟩,a⟩
    have := c true; have := c false
    omega
  have V0 : 0 < V := by omega
  have run {J : ℕ} (J0 : 0 < J) (JB : J ≤ B) (torn : ∀ k < J, ¬l.full (S+k) ∧ ¬∀ i, ¬l.here (S+k) i) :
      J ≤ (Q.toNat+price (w+2) (12*b))*V+1 ∧ ¬l.full (S+J) := by
    have JN : S+J ≤ N := by omega
    obtain ⟨p,_,_,_,_,t⟩ := l.tape (by omega) (S := S) (K := J) s JN fun k h => (torn k h).1
    have fewk := t.few.trans (odd (q := b) JN (by omega))
    have torn' : ∀ k < J, ¬Full Q (l.row (S+k)).field ∧ ¬Bare (l.row (S+k)).field :=
      fun k h => ⟨(torn k h).1,fun q => (torn k h).2 (bare_iff.mp q)⟩
    have main := dates_short (F := fun k => (l.row (S+k)).field) p J0 (by omega) t.path t.ne t.bendR t.hitR t.bendL t.hitL
      t.right t.left fewk torn' (g := w+2) (by simpa using gg)
    rw [← hV] at main
    refine ⟨main.1,fun f => ?_⟩
    have nt : Neat Q (l.row S).field := (row_fine (l := l) (by omega)).neat
    obtain ⟨i,i0,iQ,br,n,k,x,y,le⟩ := few_accounts nt.1 nt.2 c0 cQ w1 (by omega) fewF
    have shut := dates_closes (F := fun k => (l.row (S+k)).field) p J0 (by omega) t.path t.ne t.bendR t.hitR t.bendL t.hitL
      t.right t.left fewk torn' (g := w+2) (by simpa using gg) i0 iQ (by simpa using br) (by simpa using x) (by simpa using y) f
      (fun q => bare_iff.mp q 0 (link_here JN (f 0 le_rfl (by omega))).1)
    rw [← hV] at shut
    have less : n+k+90*(w+2)+90+360*(12*b)+1 ≤ Q.toNat := by omega
    have := Nat.mul_le_mul_right V less
    rw [Nat.add_mul _ 1] at this
    omega
  have ex2 : ∃ k, k ≤ B ∧ (l.full (S+k) ∨ ∀ i, ¬l.here (S+k) i) := by
    by_contra! no
    have := (run (J := B) (by omega) le_rfl fun k h => by
      have := no k h.le
      exact ⟨this.1,by push Not; exact this.2⟩).1
    omega
  obtain ⟨kB,dec⟩ := Nat.find_spec ex2
  have before := fun w h => Nat.find_min ex2 (m := w) h
  generalize Nat.find ex2 = k at *
  refine ⟨k,kB,dec.resolve_left fun f => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|k0
  · have h1 := few _ (link_here (by omega) (f 0 le_rfl (by omega))).1
    have h2 := few _ (link_here (by omega) (f (Q-2) (by omega) (by omega))).2
    omega
  exact (run k0 kB fun w h => by
    have := before w h
    push Not at this
    exact ⟨(this (by omega)).1,by push Not; exact (this (by omega)).2⟩).2 f
end Life

end
end Gacs.Paper.SteadyBirth.Erosion
