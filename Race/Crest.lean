module

public import Race.Attempt

/-! §21.11. The finish of a block. All tosses of large homes near the place o are 0, except those of one home for each number of
digits. Then a home is cut only by one with more digits, or twice by chosen ones with as many, and so it does not move
far: `farOf`. One attempt for each number of digits leads to a home with more digits than there are. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c o : ℤ} {a b s t u θ₀ θ₁ δ : Time} {L : Life e} {ρ τ D k k' d : ℕ} {hot : ℕ → ℤ} {m : ℕ → Time}

/-- How far from the place o a home with k digits may stand in the finish, in bodies. -/
def farOf (e : Round g) (D k : ℕ) : ℕ :=
  D + ∑ j ∈ Finset.range k, armOf e (4^j) + ∑ j ∈ Finset.range (k+1), armOf e (21*4^j) + 6*(k+1)

theorem farOf_succ (k : ℕ) : farOf e D (k+1) = farOf e D k + armOf e (4^k) + armOf e (21*4^(k+1)) + 6 := by
  unfold farOf
  rw [Finset.sum_range_succ _ k,Finset.sum_range_succ _ (k+1)]
  ring

theorem farOf_mono (h : k ≤ k') : farOf e D k ≤ farOf e D k' := by
  induction k',h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [farOf_succ]; omega

theorem farOf_step (h : k < k') : farOf e D k + (armOf e (4^k)+armOf e (21*4^k')+6) ≤ farOf e D k' := by
  induction k',(show k+1 ≤ k' from h) using Nat.le_induction with
  | base => rw [farOf_succ]; omega
  | succ n hn ih =>
    have := ih (by omega)
    rw [farOf_succ]
    have : farOf e D k + armOf e (4^k) ≤ farOf e D n := by omega
    omega

theorem farOf_start (k : ℕ) : D + armOf e (21*4^k) + 6 ≤ farOf e D k := by
  unfold farOf
  rw [Finset.sum_range_succ _ k]
  omega

/-- The largest number of digits. -/
def topOf (e : Round g) : ℕ := sizeRank (5*e.j.s.Q)

theorem pow_sum (n : ℕ) : 3*∑ j ∈ Finset.range n, 4^j + 1 = 4^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem farOf_top (wide : 10^6 ≤ e.j.s.Q) (small : 20*D ≤ e.j.s.Q) (h : k ≤ topOf e) : farOf e D k ≤ 17*e.j.s.Q := by
  refine (farOf_mono h).trans ?_
  have up : 4^(topOf e) ≤ 4*(5*e.j.s.Q) := pow_rank (by omega)
  generalize topOf e = T at up
  have s1 : ∀ n, ∑ j ∈ Finset.range n, armOf e (4^j) ≤ ∑ j ∈ Finset.range n, 4^j := fun n =>
    Finset.sum_le_sum fun j _ => armOf_le _
  have s2 : ∀ n, ∑ j ∈ Finset.range n, armOf e (21*4^j) ≤ 21*∑ j ∈ Finset.range n, 4^j := fun n => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => armOf_le _
  have c (n : ℕ) : armOf e n ≤ 5*e.j.s.Q/2 := min_le_right _ _
  have many : 100*T ≤ e.j.s.Q := by
    by_cases T4 : T ≤ 10000
    · omega
    have : ∀ n, 10 ≤ n → 10000*n ≤ 4^n := by
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => rw [pow_succ]; omega
    have := this T (by omega)
    omega
  unfold farOf
  rcases T with _|_|_|_|T
  · have := s1 0; have := s2 1; simp at *; omega
  · have := s1 1; have := s2 2; simp [Finset.sum_range_succ] at *; omega
  · have := s1 2; have := s2 3; simp [Finset.sum_range_succ] at *; omega
  · have := s1 3; have := s2 4; simp [Finset.sum_range_succ] at *; omega
  · have S1 : ∑ j ∈ Finset.range (T+4), armOf e (4^j) = ∑ j ∈ Finset.range (T+3), armOf e (4^j) + armOf e (4^(T+3)) := Finset.sum_range_succ _ _
    have S2 : ∑ j ∈ Finset.range (T+5), armOf e (21*4^j) = ∑ j ∈ Finset.range (T+1), armOf e (21*4^j) + armOf e (21*4^(T+1)) +
        armOf e (21*4^(T+2)) + armOf e (21*4^(T+3)) + armOf e (21*4^(T+4)) := by
      rw [Finset.sum_range_succ _ (T+4),Finset.sum_range_succ _ (T+3),Finset.sum_range_succ _ (T+2),Finset.sum_range_succ _ (T+1)]
    change D + ∑ j ∈ Finset.range (T+4), armOf e (4^j) + ∑ j ∈ Finset.range (T+5), armOf e (21*4^j) + 6*(T+5) ≤ _
    rw [S1,S2]
    have h1 := s1 (T+3)
    have h2 := s2 (T+1)
    have p1 := pow_sum (T+3)
    have p2 := pow_sum (T+1)
    have c0 := c (4^(T+3))
    have c1 := c (21*4^(T+1))
    have c2 := c (21*4^(T+2))
    have c3 := c (21*4^(T+3))
    have c4 := c (21*4^(T+4))
    have e1 : 4^(T+1+1+1+1) = 64*4^(T+1) := by ring
    have e2 : 4^(T+3) = 16*4^(T+1) := by ring
    rw [e1] at up
    rw [e2] at p1
    omega

theorem tag_width_le (t : Time) : (L.tag t).width ≤ 5*e.j.s.Q :=
  (stampWidth _).trans_le (Nat.lt_succ_iff.mp (col e.j L.c L.m.val t).core.val.size.isLt)

/-- A whole home with at least k digits, not too far from o. -/
def Stood (e : Round g) (o : ℤ) (D k : ℕ) (t : Time) : Prop :=
  ∃ L : Life e, (↑(L.b+1):Time) ≤ t ∧ L.sound t ∧ k ≤ sizeRank (L.tag t).width ∧
    |L.c - o| ≤ (farOf e D (sizeRank (L.tag t).width):ℤ)*e.j.s.B

/-- The time of the longest run. -/
def lag (e : Round g) : Time := (200*(e.j.s.plan.R*4^(topOf e)):ℕ)*e.j.s.high

/-- Only the tosses of the homes at `hot` are 1, those of `hot ρ` after the date `m ρ` and for a while; a home which has
tossed so with ρ-1 digits may have ρ digits later in the same stage. -/
structure Lull (e : Round g) (o : ℤ) (τ D : ℕ) (hot : ℕ → ℤ) (m : ℕ → Time) (θ₀ θ₁ : Time) : Prop where
  wide : 10^6 ≤ e.j.s.Q
  small : 20*D ≤ e.j.s.Q
  place : |o - e.x| ≤ 45*big (installed g).plan e.j.n
  cap : θ₁ + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop
  dyed : ∀ c, |c - o| ≤ 17*big (installed g).plan e.j.n → ∀ i : Address e.j.s, Dyed e (body e.j c i.val) θ₁
  mono : ∀ ρ, τ ≤ ρ → ρ ≤ topOf e → m ρ ≤ m (ρ+1)
  last : m (topOf e+1) ≤ θ₁
  only : ∀ ρ, τ ≤ ρ → ρ ≤ topOf e → ∀ (M : Life e) (a : Time), (↑(M.b+1):Time) ≤ a → θ₀ ≤ a → a ≤ m (ρ+1) → M.sound a →
    (M.tag a).start < M.age a → sizeRank (M.tag a).width = ρ → (face e M.c M.m a).bit = true →
      |M.c - o| ≤ 23*big (installed g).plan e.j.n → |M.c - o| ≤ (farOf e D ρ:ℤ)*e.j.s.B ∧
        (a + lag e < m ρ ∧ M.c = hot (ρ-1) ∨ m ρ ≤ a ∧ M.c = hot ρ)

namespace Lull
variable (F : Lull e o τ D hot m θ₀ θ₁)
include F

theorem mid (h : k ≤ topOf e) (near' : |c - o| ≤ (farOf e D k:ℤ)*e.j.s.B) : |c - o| ≤ 17*big (installed g).plan e.j.n := by
  refine near'.trans ?_
  have eq : big (installed g).plan e.j.n = (e.j.s.Q:ℤ)*e.j.s.B := by
    have := (limits e.j.s).1
    change ((e.j.s.next.B:ℕ):ℤ) = _
    rw [this]; push_cast; ring
  rw [eq,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (unitB e).1.le
  exact_mod_cast farOf_top F.wide F.small h

theorem midx (h : k ≤ topOf e) (near' : |c - o| ≤ (farOf e D k:ℤ)*e.j.s.B) : |c - e.x| ≤ 62*big (installed g).plan e.j.n := by
  have h1 := F.mid h near'
  have h2 := F.place
  have := abs_sub_le c o e.x
  linarith

theorem reach (a b : ℕ) : ((armOf e a+armOf e b+6:ℕ):ℤ)*e.j.s.B ≤ 6*big (installed g).plan e.j.n := by
  have eq : big (installed g).plan e.j.n = (e.j.s.Q:ℤ)*e.j.s.B := by
    have := (limits e.j.s).1
    change ((e.j.s.next.B:ℕ):ℤ) = _
    rw [this]; push_cast; ring
  rw [eq,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (unitB e).1.le
  have h1 : armOf e a ≤ 5*e.j.s.Q/2 := min_le_right _ _
  have h2 : armOf e b ≤ 5*e.j.s.Q/2 := min_le_right _ _
  have := F.wide
  have : armOf e a+armOf e b+6 ≤ 6*e.j.s.Q := by omega
  exact_mod_cast this

/-- A whole home lasts, or a loud one stands near by, or one with more digits. -/
theorem go (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (ok : L.sound a) (rank : sizeRank (L.tag a).width = k)
    (near' : |L.c - o| ≤ (farOf e D k:ℤ)*e.j.s.B) (at' : a ≤ t) (cap : t ≤ θ₁) :
    L.sound t ∧ sizeRank (L.tag t).width = k ∧ Still L k a t ∨ (∃ s ∈ Set.Icc a t, Loud e L.c 91 k s) ∨
      ∃ l : Run e, k < sizeRank l.size ∧ a ≤ l.n + lag e ∧ (l.n:Time) ≤ t ∧ |l.L.c - o| ≤ (farOf e D (sizeRank l.size):ℤ)*e.j.s.B := by
  have kT : k ≤ topOf e := rank ▸ sizeRank_mono (tag_width_le a)
  by_cases loud : ∃ s ∈ Set.Icc a t, Loud e L.c 91 k s
  · exact .inr (.inl loud)
  by_cases tall : ∃ s ∈ Set.Icc a t, Taller e L.c k s
  · obtain ⟨s,⟨s1,s2⟩,l,q,q1,q2,q3,q4,more,dist'⟩ := tall
    have size : l.size ≤ 5*e.j.s.Q := tag_width_le _
    refine .inr (.inr ⟨l,more,?_,q1.trans (q3.trans s2),?_⟩)
    · refine (s1.trans (q4.trans (add_le_add_left q2 _))).trans ?_
      have sp := (l.spans seed).2
      refine (add_le_add_left (Nat.cast_le.mpr sp) _).trans ?_
      have h1 : l.size ≤ 4^(topOf e) := size.trans (sizeRank_le.mp le_rfl).le
      have h2 : 7500*l.size ≤ e.j.s.plan.R*4^(topOf e) := Nat.mul_le_mul (le_trans (by norm_num) (huge g)) h1
      have h3 : 150*(e.j.s.plan.R*l.size) ≤ 150*(e.j.s.plan.R*4^(topOf e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      unfold lag Run.most
      rw [Run.high_eq,Nat.cast_add,add_assoc,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add]
      refine add_le_add_right (Nat.cast_le.mpr ?_) _
      rw [←add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · have st := farOf_step (e:=e) (D:=D) more
      have ar := armOf_mono (e:=e) (show 21*l.size ≤ 21*4^sizeRank l.size from Nat.mul_le_mul_left _ (sizeRank_le.mp le_rfl).le)
      have B0 := (unitB e).1
      have tri := abs_sub_le l.L.c L.c o
      have : (farOf e D k:ℤ)*e.j.s.B + ((armOf e (4^k)+armOf e (21*l.size)+6:ℕ):ℤ)*e.j.s.B ≤ (farOf e D (sizeRank l.size):ℤ)*e.j.s.B := by
        rw [←add_mul]
        refine mul_le_mul_of_nonneg_right ?_ B0.le
        exact_mod_cast (by omega : farOf e D k + (armOf e (4^k)+armOf e (21*l.size)+6) ≤ farOf e D (sizeRank l.size))
      linarith
  · push Not at loud tall
    have still : Still L k a t := ⟨lo,at',(add_le_add_left cap _).trans F.cap,F.midx kT near',
      fun i => (F.dyed _ (F.mid kT near') i).sooner cap,loud,tall⟩
    exact .inl ⟨still.whole seed ok rank,still.digits seed ok rank ⟨at',le_rfl⟩,still⟩

theorem later (h1 : τ ≤ ρ) (h : ρ ≤ k) (h2 : k ≤ topOf e+1) : m ρ ≤ m k := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (ih (by omega)).trans (F.mono n (by omega) (by omega))

theorem capM (h1 : τ ≤ ρ) (h2 : ρ ≤ topOf e+1) : m ρ ≤ θ₁ := (F.later h1 h2 le_rfl).trans F.last

/-- A loud home is the one at `hot`. -/
theorem known (_seed : Seeded) (ρτ : τ ≤ ρ) (ρT : ρ ≤ topOf e) (near' : |c - o| ≤ 17*big (installed g).plan e.j.n) (lo : θ₀ + lag e ≤ s)
    (cap : s ≤ m (ρ+1)) (loud : Loud e c 91 ρ s) : ∃ (M : Life e) (a : Time), M.c ≠ c ∧ (↑(M.b+1):Time) ≤ a ∧ a ≤ s ∧ s ≤ a + lag e ∧
      M.sound a ∧ sizeRank (M.tag a).width = ρ ∧ |M.c - o| ≤ (farOf e D ρ:ℤ)*e.j.s.B ∧
        (a + lag e < m ρ ∧ M.c = hot (ρ-1) ∨ m ρ ≤ a ∧ M.c = hot ρ) := by
  obtain ⟨M,a,m1,m2,m3,ok,start,rank,bit,ne,_,dist'⟩ := loud
  have m4 : s ≤ a + lag e := m3.trans (by
    unfold lag
    refine add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ρT)))
  have a0 : θ₀ ≤ a := le_of_add_le_add_right (lo.trans m4)
  have w := dist'.trans (F.reach _ _)
  have tri := abs_sub_le M.c c o
  obtain ⟨h1,h2⟩ := F.only ρ ρτ ρT M a m1 a0 (m2.trans cap) ok start rank bit (by linarith)
  exact ⟨M,a,ne,m1,m2,m4,ok,rank,h1,h2⟩

/-- The chosen home is not cut by a loud one. -/
theorem alone (seed : Seeded) (ρτ : τ ≤ ρ) (ρT : ρ ≤ topOf e) (near' : |c - o| ≤ 17*big (installed g).plan e.j.n) (lo : θ₀ + lag e ≤ s)
    (cap : s ≤ m (ρ+1)) (now : m ρ ≤ s) (site : c = hot ρ) : ¬Loud e c 91 ρ s := by
  intro loud
  obtain ⟨M,a,ne,_,_,m3,_,_,_,⟨h,_⟩|⟨_,h⟩⟩ := F.known seed ρτ ρT near' lo cap loud
  · exact absurd (now.trans m3) (not_le.mpr h)
  · exact ne (h.trans site.symm)

/-- A whole home is followed until later, or until there is a home with more digits. -/
theorem settle (seed : Seeded) (kτ : τ ≤ k) (lo : (↑(L.b+1):Time) ≤ a) (ok : L.sound a) (rank : sizeRank (L.tag a).width = k)
    (near' : |L.c - o| ≤ (farOf e D k:ℤ)*e.j.s.B) (early : θ₀ + 3*lag e ≤ a) (at' : a ≤ t) (cap : t ≤ m (k+1)) :
    Stood e o D k t ∨ ∃ l : Run e, k < sizeRank l.size ∧ a ≤ l.n + 3*lag e ∧ (l.n:Time) ≤ t ∧
      |l.L.c - o| ≤ (farOf e D (sizeRank l.size):ℤ)*e.j.s.B := by
  have kT : k ≤ topOf e := rank ▸ sizeRank_mono (tag_width_le a)
  have capT : t ≤ θ₁ := cap.trans (F.capM (by omega) (by omega))
  have three : 3*lag e = lag e + lag e + lag e := by ring
  rw [three] at early ⊢
  have early' : θ₀ + lag e + lag e + lag e ≤ a := by rw [add_assoc,add_assoc,←add_assoc (lag e)]; exact early
  have one : lag e ≤ lag e + lag e + lag e := le_add_self
  have two : lag e + lag e ≤ lag e + lag e + lag e := le_self_add
  have start : θ₀ + lag e ≤ a := (add_le_add_right one _).trans early
  rcases F.go seed lo ok rank near' at' capT with h|⟨s,⟨s1,s2⟩,h⟩|⟨l,h,l1,l2,l3⟩
  · exact .inl ⟨L,lo.trans at',h.1,h.2.1.ge,by rw [h.2.1]; exact near'⟩
  swap
  · exact .inr ⟨l,h,l1.trans (add_le_add_right one _),l2,l3⟩
  -- the last loud home
  have final (M : Life e) (b : Time) (m1 : (↑(M.b+1):Time) ≤ b) (m2 : b ≤ t) (mk : M.sound b) (rk : sizeRank (M.tag b).width = k)
      (m4 : |M.c - o| ≤ (farOf e D k:ℤ)*e.j.s.B) (e1 : θ₀ + lag e ≤ b) (e2 : a ≤ b + (lag e + lag e)) (now : m k ≤ b) (site : M.c = hot k) :
      Stood e o D k t ∨ ∃ l : Run e, k < sizeRank l.size ∧ a ≤ l.n + (lag e + lag e + lag e) ∧ (l.n:Time) ≤ t ∧
        |l.L.c - o| ≤ (farOf e D (sizeRank l.size):ℤ)*e.j.s.B := by
    rcases F.go seed m1 mk rk m4 m2 capT with h|⟨s',⟨s1',s2'⟩,h⟩|⟨l,h,l1,l2,l3⟩
    · exact .inl ⟨M,m1.trans m2,h.1,h.2.1.ge,by rw [h.2.1]; exact m4⟩
    · exact (F.alone seed kτ kT (F.mid kT m4) (e1.trans s1') (s2'.trans cap) (now.trans s1') site h).elim
    · refine .inr ⟨l,h,e2.trans ((add_le_add_left l1 _).trans_eq ?_),l2,l3⟩
      ring
  obtain ⟨M,b,ne,m1,m2,m3,mk,rk,m4,h⟩ := F.known seed kτ kT (F.mid kT near') (start.trans s1) (s2.trans cap) h
  have b1 : θ₀ + lag e + lag e ≤ b := le_of_add_le_add_right (early'.trans (s1.trans m3))
  have b2 : a ≤ b + lag e := s1.trans m3
  rcases h with ⟨now,site⟩|⟨now,site⟩
  swap
  · exact final M b m1 (m2.trans s2) mk rk m4 (le_self_add.trans b1) (b2.trans (add_le_add_right le_self_add _)) now site
  rcases F.go seed m1 mk rk m4 (m2.trans s2) capT with h|⟨s',⟨s1',s2'⟩,h⟩|⟨l,h,l1,l2,l3⟩
  · exact .inl ⟨M,m1.trans (m2.trans s2),h.1,h.2.1.ge,by rw [h.2.1]; exact m4⟩
  · obtain ⟨N,d,ne,n1,n2,n3,nk,rk,n4,h⟩ := F.known seed kτ kT (F.mid kT m4) ((le_self_add.trans b1).trans s1') (s2'.trans cap) h
    rcases h with ⟨_,site'⟩|⟨now,site'⟩
    · exact (ne (site'.trans site.symm)).elim
    · refine final N d n1 (n2.trans s2') nk rk n4 (le_of_add_le_add_right (b1.trans (s1'.trans n3))) ?_ now site'
      rw [←add_assoc]
      exact b2.trans (add_le_add_left (s1'.trans n3) _)
  · refine .inr ⟨l,h,b2.trans ((add_le_add_left l1 _).trans ?_),l2,l3⟩
    rw [add_assoc]
    exact add_le_add_right two _

/-- Later there is a whole home with as many digits or more. -/
theorem rise (seed : Seeded) : ∀ d k, topOf e ≤ k+d → τ ≤ k → ∀ (L : Life e) (a t : Time), (↑(L.b+1):Time) ≤ a → L.sound a →
    sizeRank (L.tag a).width = k → |L.c - o| ≤ (farOf e D k:ℤ)*e.j.s.B → θ₀ + (d+1:ℕ)*(3*lag e) ≤ a → a ≤ t → t ≤ m (k+1) → Stood e o D k t := by
  intro d
  induction d with
  | zero =>
    intro k hk kτ L a t lo ok rank near' early at' cap
    rw [show ((0+1:ℕ):Time)*(3*lag e) = 3*lag e by push_cast; ring] at early
    rcases F.settle seed kτ lo ok rank near' early at' cap with h|⟨l,h,_⟩
    · exact h
    · have := sizeRank_mono (show l.size ≤ 5*e.j.s.Q from tag_width_le _)
      unfold topOf at hk; omega
  | succ d ih =>
    intro k hk kτ L a t lo ok rank near' early at' cap
    rw [show ((d+1+1:ℕ):Time)*(3*lag e) = (d+1:ℕ)*(3*lag e) + 3*lag e by push_cast; ring,←add_assoc] at early
    have e1 : θ₀ + 3*lag e ≤ a := (add_le_add_left le_self_add _).trans early
    rcases F.settle seed kτ lo ok rank near' e1 at' cap with h|⟨l,h,l1,l2,l3⟩
    · exact h
    · have top := sizeRank_mono (show l.size ≤ 5*e.j.s.Q from tag_width_le _)
      obtain ⟨M,h1,h2,h3,h4⟩ := ih (sizeRank l.size) (by omega) (by omega) l.L l.n t (Nat.cast_le.mpr l.lo) l.ok rfl l3
        (le_of_add_le_add_right (early.trans l1)) l2 (cap.trans (F.later (by omega) (by omega) (by unfold topOf; omega)))
      exact ⟨M,h1,h2,h.le.trans h3,h4⟩

/-- The same from a run. -/
theorem from' (seed : Seeded) (l : Run e) (kτ : τ ≤ sizeRank l.size) (near' : |l.L.c - o| ≤ (farOf e D (sizeRank l.size):ℤ)*e.j.s.B)
    (early : θ₀ + (topOf e-τ+1:ℕ)*(3*lag e) ≤ l.n) (at' : (l.n:Time) ≤ t) (cap : t ≤ m (sizeRank l.size+1)) : Stood e o D (sizeRank l.size) t :=
  F.rise seed (topOf e-τ) _ (by omega) kτ l.L l.n t (Nat.cast_le.mpr l.lo) l.ok rfl near' early at' cap

/-- §21.11. One attempt for each number of digits: at the end a home would have more digits than there are. -/
theorem crest {δ : Time} (seed : Seeded) (τT : τ ≤ topOf e) (first : Stood e o D τ (m τ)) (early : θ₀ + (topOf e-τ+1:ℕ)*(3*lag e) + 3*lag e ≤ m τ)
    (long : ∀ ρ, τ ≤ ρ → ρ ≤ topOf e → m ρ + δ + ((1300*(e.j.s.plan.R*4^ρ):ℕ):Time)*e.j.s.high ≤ m (ρ+1))
    (pick : ∀ ρ, τ ≤ ρ → ρ ≤ topOf e → ∀ P : Life e → Prop, P = (fun L => ((L.b+1:ℕ):Time) ≤ m ρ ∧ L.sound (m ρ) ∧ sizeRank (L.tag (m ρ)).width = ρ ∧
        |L.c - o| ≤ (farOf e D ρ:ℤ)*e.j.s.B) → (∃ L, P L) → ∃ L, P L ∧ L.c = hot ρ ∧
          ∀ u ∈ Set.Icc (m ρ + δ) (m ρ + δ + ((1300*(e.j.s.plan.R*4^ρ):ℕ):Time)*e.j.s.high), L.sound u → sizeRank (L.tag u).width = ρ → L.age (m ρ + δ) ≤ (L.tag u).start → (L.tag u).start < L.age u →
            (face e L.c L.m u).bit = true) : False := by
  have all : ∀ i, τ+i ≤ topOf e+1 → Stood e o D (τ+i) (m (τ+i)) := by
    intro i
    induction i with
    | zero => intro _; exact first
    | succ i ih =>
      intro h
      obtain ⟨L,lo,ok,rk,near'⟩ := ih (by omega)
      have E : m τ ≤ m (τ+i) := F.later le_rfl (by omega) (by omega)
      have next := long (τ+i) (by omega) (by omega)
      have step : m (τ+i) ≤ m (τ+(i+1)) := (le_self_add.trans le_self_add).trans next
      have capN : m (τ+(i+1)) ≤ θ₁ := F.capM (by omega) h
      rcases rk.lt_or_eq with more|same
      · have top := sizeRank_mono (tag_width_le (L:=L) (m (τ+i)))
        obtain ⟨M,h1,h2,h3,h4⟩ := F.rise seed (topOf e-τ) _ (by omega) (by omega) L (m (τ+i)) (m (τ+(i+1))) lo ok rfl near'
          ((le_self_add.trans early).trans E) step (F.later (by omega) (by omega) (by unfold topOf; omega))
        exact ⟨M,h1,h2,(by omega : τ+(i+1) ≤ _).trans h3,h4⟩
      obtain ⟨M,⟨lo,ok,rk,near'⟩,site,one⟩ := pick (τ+i) (by omega) (by omega) _ rfl ⟨L,lo,ok,same.symm,by rw [same]; exact near'⟩
      have kT : τ+i ≤ topOf e := by omega
      have e1 : θ₀ + lag e ≤ m (τ+i) := by
        refine le_trans ?_ (early.trans E)
        rw [add_assoc]
        refine add_le_add_right (le_trans ?_ le_add_self) _
        exact le_mul_of_one_le_left zero_le (by norm_num)
      rcases F.go seed lo ok rk near' step capN with ⟨_,_,still⟩|⟨s,⟨s1,s2⟩,h⟩|⟨l,h,l1,l2,l3⟩
      · have a1 : m (τ+i) ≤ m (τ+i)+δ := le_self_add
        have a2 : m (τ+i)+δ ≤ m (τ+(i+1)) := le_self_add.trans next
        exact (((still.later a1 a2).sooner le_self_add next).over seed le_rfl ((still.sooner a1 a2).whole seed ok rk) (still.digits seed ok rk ⟨a1,a2⟩)
          fun u hu => one u hu ((still.sooner (a1.trans hu.1) (hu.2.trans next)).whole seed ok rk) (still.digits seed ok rk ⟨a1.trans hu.1,hu.2.trans next⟩)).elim
      · exact (F.alone seed (by omega) kT (F.mid kT near') (e1.trans s1) s2 s1 site h).elim
      · have top := sizeRank_mono (show l.size ≤ 5*e.j.s.Q from tag_width_le _)
        obtain ⟨M,h1,h2,h3,h4⟩ := F.from' seed l (by omega) l3 (by
            refine le_of_add_le_add_right (a:=lag e) (le_trans ?_ ((early.trans E).trans l1))
            exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _) l2 (F.later (by omega) (by omega) (by unfold topOf; omega))
        exact ⟨M,h1,h2,(by omega : τ+(i+1) ≤ _).trans h3,h4⟩
  obtain ⟨L,_,_,h,_⟩ := all (topOf e+1-τ) (by omega)
  have := sizeRank_mono (tag_width_le (L:=L) (m (τ+(topOf e+1-τ))))
  unfold topOf at *
  omega

end Lull
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Lull.crest
