module

public import Cont.Track

/-! **A row wears out also when its center is retired again and again.** A tracked gap which closes hands over to any
other gap. The number of pieces does not depend on the gap and a closing gap has no width, so this costs a constant. An
odd event, such as a retirement, also costs a constant. So the total time in which a row is neither complete nor empty
is bounded, with no assumption on the ages of the cells. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D N n k : ℕ} {a c : Field} {i j : ℤ}

/-- One side with its account. -/
def Side (Q : ℤ) (n : ℕ) (x : Row) : Prop := Empty x ∨ Kept Q n x

namespace Duel
variable {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} (R : Duel Q M D x y tx ty T N)
include R

theorem side_on {t u : ℕ} (tu : t ≤ u) (uN : u ≤ N) (h : Side Q n (x t)) : Side Q n (x u) := by
  induction u, tu using Nat.le_induction with
  | base => exact h
  | succ u tu ih =>
    rcases ih (by omega) with e|⟨P,s,b,b0,s0,hh,c⟩
    · exact .inl (R.stay_empty (by omega) e)
    · rcases R.held_next b0 (by omega) hh with q|q
      · exact .inr ⟨P,s,b,b0,s0,q,c⟩
      · exact q.renew (R.left _ uN) (by omega)

/-- The time of a duel is paid by the two accounts. -/
theorem spend (mono : Monotone T) (m : ℕ) : ∀ t ≤ N, ∀ n k : ℕ, n+k ≤ m → Side Q n (x t) → Side Q k (y t) →
    (Empty (x N) ∧ Empty (y N)) ∨ ∃ n' k', Side Q n' (x N) ∧ Side Q k' (y N) ∧
      T N+(n'+k')*(221*(M+D)) ≤ T t+(n+k+1)*(221*(M+D)) := by
  induction m with
  | zero =>
    intro t tN n k l hx hy
    have no {n : ℕ} {a : Row} (n0 : n = 0) (h : Side Q n a) : Empty a := h.resolve_right fun ⟨P,s,_,_,s0,_,c⟩ => by
      have : (0:ℤ) ≤ (top+1:ℤ)*P := by positivity
      omega
    exact .inl ⟨R.stay_empty' tN le_rfl (no (by omega) hx),R.swap.stay_empty' tN le_rfl (no (by omega) hy)⟩
  | succ m ih =>
    intro t tN n k l hx hy
    by_cases void : Empty (x t) ∧ Empty (y t)
    · exact .inl ⟨R.stay_empty' tN le_rfl void.1,R.swap.stay_empty' tN le_rfl void.2⟩
    obtain ⟨u,_,uN,d,e⟩ := R.round mono tN hx hy void
    rcases e with rfl|⟨n',k',l',hx',hy'⟩
    · refine .inr ⟨n,k,R.side_on tN le_rfl hx,R.swap.side_on tN le_rfl hy,?_⟩
      rw [Nat.add_mul (n+k) 1,Nat.one_mul]; omega
    · refine (ih u uN n' k' (by omega) hx' hy').imp_right ?_
      rintro ⟨a,b,p,q,w⟩
      refine ⟨a,b,p,q,w.trans ?_⟩
      have := Nat.mul_le_mul_right (221*(M+D)) l'
      rw [Nat.add_mul (n+k) 1,Nat.one_mul]; omega

end Duel

theorem pieces_empty {x : Row} (h : Empty x) : pieces x Q = 0 := by
  unfold pieces
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  exact fun i hi => (mem_starts.mp hi).2.1 (h i)

/-- After an odd event the side has at most one more piece, and its edge is at most one slot further out. -/
def Near (Q : ℤ) (x y : Row) : Prop := pieces y Q ≤ pieces x Q+1 ∧
  ∀ e, 0 ≤ e → (∀ m, e ≤ m → x.cell m = none) → ∀ m, e+1 ≤ m → y.cell m = none

theorem Side.near {x y : Row} (sx : Sound Q x) (sy : Sound Q y) (h : Side Q n x) (w : Near Q x y) : Side Q (n+88) y := by
  have few : (pieces y Q:ℤ) ≤ pieces x Q+1 := by exact_mod_cast w.1
  by_cases v : Empty x
  · have := pieces_empty (Q := Q) v
    refine renew sy (e := 1) (fun m q => w.2 0 le_rfl (fun m _ => v m) m (by omega)) ?_
    unfold top; push_cast; omega
  · have hk := h.resolve_left v
    have ex : ∃ i, x.cell i ≠ none := by by_contra! q; exact v q
    obtain ⟨s,on,most⟩ := last_cell (p := fun i => x.cell i ≠ none) (e := Q) (fun i on => sx.high i on) ex
    have f := hk.floor sx on
    refine renew sy (e := s+1+1) (w.2 (s+1) (by have := sx.low s on; omega) fun m q => ?_) ?_
    · by_contra p; have := most m p; omega
    · unfold top at *; push_cast at *; omega

/-- What an odd event may do at each gap. -/
structure Odd (Q : ℤ) (a c : Field) : Prop where
  more : gaps Q c ≤ gaps Q a+2
  way : ∀ i, 0 ≤ i → i < Q-1 → ¬a.link i → (∃ i' j, Gauge Q a i i' ∧ 0 ≤ j ∧ j < Q-1 ∧ ¬c.link j ∧
      Near Q (part a i') (part c j) ∧ Near Q (part (a.flip Q) (Q-2-i')) (part (c.flip Q) (Q-2-j))) ∨
    (Shut Q a i ∧ gaps Q c+1 ≤ gaps Q a ∧ mass Q c ≤ mass Q a)

section accounts
variable (td : Tidy Q a) (ld : ∀ i z, a.cell i = some z → z.lev ≤ top) (i0 : 0 ≤ i) (iQ : i < Q-1) (br : ¬a.link i)
include td ld

theorem view_sound : Sound Q a.view := by
  refine ⟨fun i o => td.low i (view_on.mp o),fun i o => td.high i (view_on.mp o),
    fun i o => view_on.mpr (td.left i o),fun i o => view_on.mpr (td.right i o),fun i z o => ?_⟩
  simp only [Field.view,Option.map_eq_some_iff] at o
  obtain ⟨w,p,rfl⟩ := o; exact ld i w p

theorem left_sound : Sound Q (part a i) := upto_sound (view_sound td ld)
theorem right_sound : Sound Q (part (a.flip Q) (Q-2-i)) := upto_sound (flip_view_sound (view_sound td ld))

include br

theorem split_mass : (pieces (part a i) Q:ℤ)+pieces (part (a.flip Q) (Q-2-i)) Q = mass Q a := by
  rw [split_pieces td ld br]; unfold mass gaps; ring

include i0 iQ

/-- Fresh accounts at any gap. -/
theorem open_accounts : ∃ n k : ℕ, Side Q n (part a i) ∧ Side Q k (part (a.flip Q) (Q-2-i)) ∧ (n+k:ℤ) ≤ 44*mass Q a+Q := by
  have s := split_mass td ld br
  refine ⟨44*pieces (part a i) Q+(i+1).toNat,44*pieces (part (a.flip Q) (Q-2-i)) Q+(Q-1-i).toNat,
    renew (left_sound td ld) (e := i+1) (fun m q => ?_) ?_,renew (right_sound td ld) (e := Q-1-i) (fun m q => ?_) ?_,?_⟩
  · by_contra on; have := (part_on.mp on).1; omega
  · unfold top; push_cast; omega
  · by_contra on; have := (part_on.mp on).1; omega
  · unfold top; push_cast; omega
  · push_cast; omega

omit i0 iQ in
/-- The accounts at a closing gap are nearly full. -/
theorem Shut.floor (s : Shut Q a i) (h : Side Q n (part a i)) (h' : Side Q k (part (a.flip Q) (Q-2-i))) :
    44*mass Q a+Q ≤ n+k+87 := by
  obtain ⟨l,r,l1,li,ir,rQ,rl,onl,onr,free⟩ := s
  have sp := split_mass td ld br
  have left : (44:ℤ)*pieces (part a i) Q+l+1 ≤ n+43 := by
    by_cases l0 : 0 ≤ l
    · have on : (part a i).cell l ≠ none := part_on.mpr ⟨li,onl l0⟩
      have := (h.resolve_left fun v => on (v l)).floor (left_sound td ld) on
      unfold top at this; push_cast at this; omega
    · have v : Empty (part a i) := fun m => by
        by_contra on
        obtain ⟨x,y⟩ := part_on.mp on
        have := td.low m y
        exact y (free m (by omega) (by omega))
      rw [pieces_empty v]; push_cast; omega
  have right : (44:ℤ)*pieces (part (a.flip Q) (Q-2-i)) Q+(Q-r) ≤ k+43 := by
    by_cases r0 : r < Q
    · have on : (part (a.flip Q) (Q-2-i)).cell (Q-1-r) ≠ none := part_on.mpr ⟨by omega,by simpa [Field.flip] using onr r0⟩
      have := (h'.resolve_left fun v => on (v _)).floor (right_sound td ld) on
      unfold top at this; push_cast at this; omega
    · have v : Empty (part (a.flip Q) (Q-2-i)) := fun m => by
        by_contra on
        obtain ⟨x,y⟩ := part_on.mp on
        have y : a.cell (Q-1-m) ≠ none := by simpa [Field.flip] using y
        have := td.high _ y
        exact y (free _ (by omega) (by omega))
      rw [pieces_empty v]; push_cast; omega
  omega

end accounts

theorem gaps_nonneg (td : Tidy Q a) (ld : ∀ i z, a.cell i = some z → z.lev ≤ top) : 0 ≤ gaps Q a := by
  have := pieces_eq (b := a.view) (view_sound td ld)
  have e1 : ((Finset.Ico 0 Q).filter fun i => a.view.link i) = links Q a := rfl
  have e2 : ((Finset.Ico 0 Q).filter fun i => a.view.cell i ≠ none) = cells Q a := by
    ext i; simp only [cells,Finset.mem_filter,view_on]
  rw [e1,e2] at this
  unfold gaps; omega

/-- The number of odd events from t on. -/
def odds (o : ℕ → Prop) (t N : ℕ) : ℕ := ((Finset.range N).filter fun s => t ≤ s ∧ o s).card

theorem odds_step {o : ℕ → Prop} {t s : ℕ} (ts : t ≤ s) (sN : s < N) (h : o s) : odds o (s+1) N+1 ≤ odds o t N := by
  have sub : insert s ((Finset.range N).filter fun q => s+1 ≤ q ∧ o q) ⊆ (Finset.range N).filter fun q => t ≤ q ∧ o q := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|q
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sN,ts,h⟩
    · obtain ⟨x,y,z⟩ := Finset.mem_filter.mp q
      exact Finset.mem_filter.mpr ⟨x,by omega,z⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_insert_of_notMem (by simp)] at this

theorem odds_mono {o : ℕ → Prop} {t s : ℕ} (ts : t ≤ s) : odds o s N ≤ odds o t N := by
  refine Finset.card_le_card fun m hm => ?_
  obtain ⟨x,y,z⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨x,by omega,z⟩

variable {f : ℕ → Field} {r l : ℕ → ℤ → Prop} {T : ℕ → ℕ} {o : ℕ → Prop}

/-- **The time without a decision is paid by the accounts, the gaps and the odd events.** -/
theorem Base.wear (B : Base Q M D f r l T N) (mono : Monotone T) (tick : ∀ t < N, T (t+1) ≤ T t+1) (some' : 0 < M+D)
    (act : ∀ t < N, ¬o t → Act Q (f t) (f (t+1)) (r t) (l t))
    (odd : ∀ t < N, o t → Odd Q (f t) (f (t+1)))
    (undecided : ∀ t ≤ N, (∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬(f t).link i) ∧ ∃ i, (f t).cell i ≠ none) (m : ℕ) :
    ∀ t ≤ N, N ≤ t+m → ∀ i, 0 ≤ i → i < Q-1 → ¬(f t).link i → ∀ n k : ℕ, Side Q n (part (f t) i) →
      Side Q k (part ((f t).flip Q) (Q-2-i)) →
      T N ≤ T t+(n+k+90*(gaps Q (f t)).toNat+1+360*odds o t N)*(221*(M+D)) := by
  induction m with
  | zero =>
    intro t tN nm i _ _ _ n k _ _
    obtain rfl : t = N := by omega
    exact Nat.le_add_right _ _
  | succ m ih =>
    intro t tN nm i i0 iQ br n k hx hy
    -- the next odd event
    obtain ⟨s,ts,sN,calm,stop⟩ : ∃ s, t ≤ s ∧ s ≤ N ∧ (∀ w, t ≤ w → w < s → ¬o w) ∧ (s = N ∨ (s < N ∧ o s)) := by
      by_cases ex : ∃ s, t ≤ s ∧ s < N ∧ o s
      · obtain ⟨a,b,c⟩ := Nat.find_spec ex
        exact ⟨Nat.find ex,a,b.le,fun w p q h => Nat.find_min ex q ⟨p,by omega,h⟩,.inr ⟨b,c⟩⟩
      · exact ⟨N,tN,le_rfl,fun w p q h => ex ⟨w,p,q,h⟩,.inl rfl⟩
    have B' := B.shift (s := t) (n := s-t) (by omega)
    have act' : ∀ w < s-t, Act Q (f (t+w)) (f (t+(w+1))) (r (t+w)) (l (t+w)) := fun w h => act (t+w) (by omega) (calm _ (by omega) (by omega))
    obtain ⟨u,us,g,g0,g1,g2,e⟩ := trail (f := fun w => f (t+w)) B'.tidy act' i0 iQ br (s-t) le_rfl
    have R := (B'.shift (s := 0) (n := u) (by omega)).duel (k := g) (fun w h => by simpa using act' w (by omega))
      (fun w h => by simpa using g1 w h) (fun w h => by simpa using (g2 w h).1)
    have fewer : ∀ w ≤ u, gaps Q (f (t+w)) ≤ gaps Q (f t) := fun w => by
      induction w with
      | zero => exact fun _ => le_rfl
      | succ w iw => exact fun h => (g2 w (by omega)).2.trans (iw (by omega))
    have vN : t+u ≤ N := by omega
    obtain ⟨p,q,w⟩ := g1 u le_rfl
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
    have td := B.tidy (t+u) vN
    have ld := B.load (t+u) vN
    have unit : T (t+u)+1 ≤ T (t+u)+221*(M+D) := by omega
    -- go on after one more event
    have go (lt : t+u < N) (i2 : ℤ) (a0 : 0 ≤ i2) (aQ : i2 < Q-1) (ab : ¬(f (t+u+1)).link i2) (n2 k2 : ℕ)
        (x2 : Side Q n2 (part (f (t+u+1)) i2)) (y2 : Side Q k2 (part ((f (t+u+1)).flip Q) (Q-2-i2)))
        (le : n2+k2+90*(gaps Q (f (t+u+1))).toNat+360*odds o (t+u+1) N+2 ≤
          n'+k'+90*(gaps Q (f t)).toNat+360*odds o t N) :
        T N ≤ T t+(n+k+90*(gaps Q (f t)).toNat+1+360*odds o t N)*(221*(M+D)) := by
      have step := ih (t+u+1) lt (by omega) i2 a0 aQ ab n2 k2 x2 y2
      have near := tick (t+u) lt
      have := Nat.mul_le_mul_right (221*(M+D)) le
      generalize 221*(M+D) = V at *
      nlinarith
    -- hand over to another gap after a closure
    have hand (lt : t+u < N) (sh : Shut Q (f (t+u)) (g u)) (g3 : gaps Q (f (t+u+1))+1 ≤ gaps Q (f (t+u)))
        (ms : mass Q (f (t+u+1)) ≤ mass Q (f (t+u))) :
        T N ≤ T t+(n+k+90*(gaps Q (f t)).toNat+1+360*odds o t N)*(221*(M+D)) := by
      have lt' : t+u+1 ≤ N := lt
      obtain ⟨⟨i2,a0,aQ,ab⟩,_⟩ := undecided (t+u+1) lt'
      obtain ⟨n2,k2,x2,y2,c2⟩ := open_accounts (B.tidy _ lt') (B.load _ lt') a0 aQ ab
      have fl := sh.floor td ld w hx' hy'
      have od := odds_mono (o := o) (N := N) (show t ≤ t+u+1 by omega)
      have nn : 0 ≤ gaps Q (f (t+u+1)) := gaps_nonneg (B.tidy _ lt') (B.load _ lt')
      exact go lt i2 a0 aQ ab n2 k2 x2 y2 (by omega)
    rcases e with rfl|⟨lt,sh,g3⟩
    · have ev : t+(s-t) = s := by omega
      rcases stop with rfl|⟨lt,os⟩
      · rw [ev] at pay
        have z : (0:ℕ) ≤ (n'+k')*(221*(M+D)) := Nat.zero_le _
        have := Nat.mul_le_mul_right (221*(M+D)) (show n+k+1 ≤ n+k+90*(gaps Q (f t)).toNat+1+360*odds o t s by omega)
        omega
      · have lt : t+(s-t) < N := by omega
        have O := odd _ lt (by rwa [ev])
        rcases O.way _ p q w with ⟨i',j,ga,j0,jQ,jb,n1,n2⟩|⟨sh,g3,ms⟩
        · have more := O.more
          have st := odds_step (o := o) (N := N) (s := t+(s-t)) (show t ≤ t+(s-t) by omega) lt (by rwa [ev])
          have lt' : t+(s-t)+1 ≤ N := lt
          simp only [ga.part td,ga.flip.part td.flip] at hx' hy'
          refine go lt j j0 jQ jb (n'+88) (k'+88)
            (hx'.near (left_sound td ld) (left_sound (B.tidy _ lt') (B.load _ lt')) n1)
            (hy'.near (right_sound td ld) (right_sound (B.tidy _ lt') (B.load _ lt')) n2) ?_
          have := gaps_nonneg td ld
          omega
        · exact hand lt sh g3 ms
    · have lt : t+u < N := by omega
      exact hand lt sh g3 ((act _ lt (calm _ (by omega) (by omega))).mass td (B.tidy _ lt))

/-- **A row with K odd events is decided within (135 Q+181+360 K) rounds.** -/
theorem Base.decided (B : Base Q M D f r l T N) (mono : Monotone T) (tick : ∀ t < N, T (t+1) ≤ T t+1) (some' : 0 < M+D)
    (act : ∀ t < N, ¬o t → Act Q (f t) (f (t+1)) (r t) (l t)) (odd : ∀ t < N, o t → Odd Q (f t) (f (t+1)))
    (late : T 0+(135*Q.toNat+181+360*odds o 0 N)*(221*(M+D)) < T N) :
    ∃ t ≤ N, (∀ i, 0 ≤ i → i < Q-1 → (f t).link i) ∨ ∀ i, (f t).cell i = none := by
  by_contra! no
  have undecided : ∀ t ≤ N, (∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬(f t).link i) ∧ ∃ i, (f t).cell i ≠ none := no
  obtain ⟨⟨i,i0,iQ,br⟩,_⟩ := undecided 0 (by omega)
  have td := B.tidy 0 (by omega)
  have ld := B.load 0 (by omega)
  obtain ⟨n,k,x,y,c⟩ := open_accounts td ld i0 iQ br
  have main := B.wear mono tick some' act odd undecided N 0 (by omega) (by omega) i i0 iQ br n k x y
  have few : mass Q (f 0) ≤ Q := by
    have : (cells Q (f 0)).card ≤ Q.toNat := by
      have := Finset.card_filter_le (Finset.Ico 0 Q) (fun i => (f 0).cell i ≠ none)
      simpa [cells] using this
    unfold mass gaps; omega
  have e : ends Q (f 0) ≤ 2 := by unfold ends; split <;> split <;> omega
  have g : gaps Q (f 0) ≤ Q+2 := by unfold mass at few; omega
  have := Nat.mul_le_mul_right (221*(M+D)) (show n+k+90*(gaps Q (f 0)).toNat+1+360*odds o 0 N ≤
    135*Q.toNat+181+360*odds o 0 N by omega)
  omega

end
end Gacs.Paper.SteadyBirth.Erosion
