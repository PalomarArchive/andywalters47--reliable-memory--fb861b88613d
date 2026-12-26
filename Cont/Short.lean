module

public import Cont.Dates

/-! **A row which closes has closed early.** When a gap closes its accounts are nearly full. So a row with few pieces
which is complete again at some date was broken only for a bounded number of rounds, whatever its width. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D N K : ℕ} {f : ℕ → Field} {r l : ℕ → ℤ → Prop} {T : ℕ → ℕ} {o : ℕ → Prop}

/-- The width Q of the accounts is left when a row becomes complete. -/
theorem Base.closes (B : Base Q M D f r l T N) (mono : Monotone T) (tick : ∀ t < N, T (t+1) ≤ T t+1) (some' : 0 < M+D)
    (act : ∀ t < N, ¬o t → Act Q (f t) (f (t+1)) (r t) (l t))
    (odd : ∀ t < N, o t → Odd Q (f t) (f (t+1)))
    (undecided : ∀ t < N, (∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬(f t).link i) ∧ ∃ i, (f t).cell i ≠ none) (full : Full Q (f N)) (m : ℕ) :
    ∀ t < N, N ≤ t+m → ∀ i, 0 ≤ i → i < Q-1 → ¬(f t).link i → ∀ n k : ℕ, Side Q n (part (f t) i) →
      Side Q k (part ((f t).flip Q) (Q-2-i)) →
      T N+Q.toNat*(221*(M+D)) ≤ T t+(n+k+90*(gaps Q (f t)).toNat+90+360*odds o t N)*(221*(M+D)) := by
  induction m with
  | zero => intro t tN nm; omega
  | succ m ih =>
    intro t tN nm i i0 iQ br n k hx hy
    obtain ⟨s,ts,sN,calm,stop⟩ : ∃ s, t ≤ s ∧ s ≤ N ∧ (∀ w, t ≤ w → w < s → ¬o w) ∧ (s = N ∨ (s < N ∧ o s)) := by
      by_cases ex : ∃ s, t ≤ s ∧ s < N ∧ o s
      · obtain ⟨a,b,c⟩ := Nat.find_spec ex
        exact ⟨Nat.find ex,a,b.le,fun w p q h => Nat.find_min ex q ⟨p,by omega,h⟩,.inr ⟨b,c⟩⟩
      · exact ⟨N,tN.le,le_rfl,fun w p q h => ex ⟨w,p,q,h⟩,.inl rfl⟩
    have B' := B.shift (s := t) (n := s-t) (by omega)
    have act' : ∀ w < s-t, Act Q (f (t+w)) (f (t+(w+1))) (r (t+w)) (l (t+w)) := fun w h => act (t+w) (by omega) (calm _ (by omega) (by omega))
    obtain ⟨u,us,g,g0,g1,g2,e⟩ := trail (f := fun w => f (t+w)) B'.tidy act' i0 iQ br (s-t) le_rfl
    have R := (B'.shift (s := 0) (n := u) (by omega)).duel (k := g) (fun w h => by simpa using act' w (by omega))
      (fun w h => by simpa using g1 w h) (fun w h => by simpa using (g2 w h).1)
    have fewer : ∀ w ≤ u, gaps Q (f (t+w)) ≤ gaps Q (f t) := fun w => by
      induction w with
      | zero => exact fun _ => le_rfl
      | succ w iw => exact fun h => (g2 w (by omega)).2.trans (iw (by omega))
    obtain ⟨p,q,w⟩ := g1 u le_rfl
    have vN : t+u < N := by
      rcases Nat.lt_or_ge (t+u) N with h|h
      · exact h
      · have e : t+u = N := by omega
        exact absurd (by have := full (g u) p q; rwa [← e] at this) w
    have paid := R.spend (fun a b h => mono (by omega)) (n+k) 0 (by omega) n k le_rfl
      (by simpa [g0] using hx) (by simpa [g0] using hy)
    simp only [zero_add,add_zero] at paid
    rcases paid with ⟨v1,v2⟩|⟨n',k',hx',hy',pay⟩
    · obtain ⟨x,on⟩ := (undecided (t+u) vN).2
      exfalso
      rcases le_or_gt x (g u) with b|b
      · exact part_on.mpr ⟨b,on⟩ (v1 x)
      · exact part_on.mpr ⟨by omega,by simpa [Field.flip] using on⟩ (v2 (Q-1-x))
    have few := Int.toNat_le_toNat (fewer u le_rfl)
    have td := B.tidy (t+u) vN.le
    have ld := B.load (t+u) vN.le
    have unit : T (t+u)+1 ≤ T (t+u)+221*(M+D) := by omega
    have go (lt : t+u+1 < N) (i2 : ℤ) (a0 : 0 ≤ i2) (aQ : i2 < Q-1) (ab : ¬(f (t+u+1)).link i2) (n2 k2 : ℕ)
        (x2 : Side Q n2 (part (f (t+u+1)) i2)) (y2 : Side Q k2 (part ((f (t+u+1)).flip Q) (Q-2-i2)))
        (le : n2+k2+90*(gaps Q (f (t+u+1))).toNat+360*odds o (t+u+1) N+2 ≤
          n'+k'+90*(gaps Q (f t)).toNat+360*odds o t N) :
        T N+Q.toNat*(221*(M+D)) ≤ T t+(n+k+90*(gaps Q (f t)).toNat+90+360*odds o t N)*(221*(M+D)) := by
      have step := ih (t+u+1) lt (by omega) i2 a0 aQ ab n2 k2 x2 y2
      have near := tick (t+u) vN
      have := Nat.mul_le_mul_right (221*(M+D)) le
      generalize 221*(M+D) = V at *
      nlinarith
    have hand (sh : Shut Q (f (t+u)) (g u)) (g3 : gaps Q (f (t+u+1))+1 ≤ gaps Q (f (t+u)))
        (ms : mass Q (f (t+u+1)) ≤ mass Q (f (t+u))) :
        T N+Q.toNat*(221*(M+D)) ≤ T t+(n+k+90*(gaps Q (f t)).toNat+90+360*odds o t N)*(221*(M+D)) := by
      have fl := sh.floor td ld w hx' hy'
      rcases Nat.lt_or_ge (t+u+1) N with lt|ge
      · obtain ⟨⟨i2,a0,aQ,ab⟩,_⟩ := undecided (t+u+1) lt
        obtain ⟨n2,k2,x2,y2,c2⟩ := open_accounts (B.tidy _ lt.le) (B.load _ lt.le) a0 aQ ab
        have od := odds_mono (o := o) (N := N) (show t ≤ t+u+1 by omega)
        have nn : 0 ≤ gaps Q (f (t+u+1)) := gaps_nonneg (B.tidy _ lt.le) (B.load _ lt.le)
        exact go lt i2 a0 aQ ab n2 k2 x2 y2 (by omega)
      · have e : t+u+1 = N := by omega
        have near := tick (t+u) vN
        rw [e] at near
        have sp := split_mass td ld w
        have := Nat.mul_le_mul_right (221*(M+D)) (show Q.toNat+(n+k+1)+1 ≤ n'+k'+
          (n+k+90*(gaps Q (f t)).toNat+90+360*odds o t N) by omega)
        generalize 221*(M+D) = V at *
        nlinarith
    rcases e with rfl|⟨lt,sh,g3⟩
    · have ev : t+(s-t) = s := by omega
      rcases stop with rfl|⟨_,os⟩
      · omega
      · have O := odd _ vN (by rwa [ev])
        rcases O.way _ p q w with ⟨i',j,ga,j0,jQ,jb,n1,n2⟩|⟨sh,g3,ms⟩
        · have more := O.more
          have st := odds_step (o := o) (N := N) (s := t+(s-t)) (show t ≤ t+(s-t) by omega) vN (by rwa [ev])
          have lt' : t+(s-t)+1 ≤ N := vN
          have lt : t+(s-t)+1 < N := by
            rcases lt'.lt_or_eq with h|h
            · exact h
            · exact absurd (by have := full j j0 jQ; rwa [← h] at this) jb
          simp only [ga.part td,ga.flip.part td.flip] at hx' hy'
          refine go lt j j0 jQ jb (n'+88) (k'+88)
            (hx'.near (left_sound td ld) (left_sound (B.tidy _ lt') (B.load _ lt')) n1)
            (hy'.near (right_sound td ld) (right_sound (B.tidy _ lt') (B.load _ lt')) n2) ?_
          have := gaps_nonneg td ld
          omega
        · exact hand sh g3 ms
    · exact hand sh g3 ((act _ vN (calm _ (by omega) (by omega))).mass td (B.tidy _ vN))

/-- What a row with g gaps and at most g pieces costs. -/
def price (g K : ℕ) : ℕ := 134*g+92+360*K

variable {F : ℕ → Field}

/-- **A row observed at integer dates which is broken all the time** from a state with few gaps lasts at most Q rounds,
and only a constant number of rounds when it is complete at the end. -/
theorem dates_short {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label)) (N0 : 0 < N) (some' : 0 < M+2+(D+2))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2.1 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N)
    (few : ((List.range N).map fun n => oddities (l n)).sum ≤ K)
    (torn : ∀ n < N, ¬Full Q (F n) ∧ ¬Bare (F n)) {g : ℕ} (small : gaps Q (F 0) ≤ g) :
    N ≤ (Q.toNat+price g K)*(221*(M+2+(D+2)))+1 ∧
      (Full Q (F N) → ¬Bare (F N) → N ≤ price g K*(221*(M+2+(D+2)))+1) := by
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
  obtain ⟨⟨i,i0,iQ,br⟩,_⟩ := two 0 (low 0 (Nat.zero_le _))
  have td := B.tidy 0 (Nat.zero_le _)
  have ld := B.load 0 (Nat.zero_le _)
  obtain ⟨n,k',x,y,c⟩ := open_accounts td ld i0 iQ br
  have ms : mass Q (f 0) ≤ g := by rw [f0]; unfold mass; omega
  have gs : (gaps Q (f 0)).toNat ≤ g := by rw [f0]; omega
  have T00 := T0 N0
  constructor
  · have main := (base t1k).wear (o := fun w => (e w).2.2) mono (fun t h => tick t (by omega)) some'
      (fun t h => actE t (by omega)) (fun t h => oddE t (by omega)) (fun t h => two t (low t h)) t1 0 (by omega) (by omega)
      i i0 iQ br n k' x y
    have := Nat.mul_le_mul_right (221*(M+2+(D+2))) (show n+k'+90*(gaps Q (f 0)).toNat+1+360*odds (fun w => (e w).2.2) 0 t1 ≤
      Q.toNat+price g K by have := pre t1k; unfold price; omega)
    omega
  · intro fu ba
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
      Q.toNat+price g K by have := pre t0k; unfold price; omega)
    rw [Nat.add_mul Q.toNat] at this
    omega

end
end Gacs.Paper.SteadyBirth.Erosion
