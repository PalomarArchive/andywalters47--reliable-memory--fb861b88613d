module

public import Strong32.Hits
public import Strong32.Shade

/-! Theorem 3.2 with one fixed rate matrix, step 7. The trace of a wrong color runs back to an illegal move.
A copy can hide a wrong color for one dwell period only: close to every tainted place there is a dirty tile
or a wrong shown letter at one of the check rows, the multiples of g. So the whole trace is explained by
trees, and the illegal move at its end lies at a distance which is paid by the rank of a tree. -/

@[expose] public section

namespace Strong32
open Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Triple Field read line localRow)
open Seven (Paths MarkedRule timeMark attach tick)
open scoped Classical
noncomputable section
variable {m q d M g : ℕ} {Tr : MarkedRule q} {w : Paths (bits m q)} {x : ℤ}

theorem hand_most {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j) :
    hand m (w n x) ≤ hand m (w u x) + count m Tr w x u n := by
  induction n, l using Nat.le_induction with
  | base => simp [count_self]
  | succ n l ih =>
    have i := ih (fun j a b => ok j a (by omega))
    rw [count_succ l]
    by_cases t : tick (moves m Tr) x n w
    · rw [ite_eq_left t,hand_tick t]; split <;> omega
    · rw [ite_eq_right t,(ok n l (by omega)).resolve_right t]; exact i

/-- Without a move from hand position 0 there are fewer moves than positions. -/
theorem few_moves {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j)
    (no : ∀ j, u ≤ j → j < n → ¬(tick (moves m Tr) x j w ∧ hand m (w j x) = 0)) : count m Tr w x u n < 2^m := by
  have two : 0 < 2^m := by positivity
  suffices H : (hand m (w n x) = 0 ∧ count m Tr w x u n < 2^m) ∨
      (1 ≤ hand m (w u x) ∧ 1 ≤ hand m (w n x) ∧ hand m (w u x)+count m Tr w x u n = hand m (w n x)) by
    have := hand_lt m (w n x)
    omega
  induction n, l using Nat.le_induction with
  | base => rw [count_self]; omega
  | succ n l ih =>
    have i := ih (fun j a b => ok j a (by omega)) (fun j a b => no j a (by omega))
    rw [count_succ l]
    by_cases t : tick (moves m Tr) x n w
    · have z : hand m (w n x) ≠ 0 := fun h => no n l (by omega) ⟨t,h⟩
      have := hand_lt m (w n x)
      rw [ite_eq_left t,hand_tick t]
      split <;> omega
    · rw [ite_eq_right t,(ok n l (by omega)).resolve_right t]; exact i

/-- A change of the shown letter comes from a wrap. -/
theorem wrap_between {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j)
    (ne : out m (w u x) ≠ out m (w n x)) : ∃ j, u ≤ j ∧ j < n ∧ tick (moves m Tr) x j w ∧ hand m (w j x)+1 = 2^m := by
  induction n, l using Nat.le_induction with
  | base => exact absurd rfl ne
  | succ n l ih =>
    by_cases e : out m (w u x) = out m (w n x)
    · have k : out m (w (n+1) x) ≠ out m (w n x) := fun h => ne (e.trans h.symm)
      have g := ok n l (by omega)
      refine ⟨n,l,by omega,?_,(wraps g k).1⟩
      exact g.resolve_left fun h => k (by rw [h])
    · obtain ⟨j,a,b,c⟩ := ih (fun j a b => ok j a (by omega)) e
      exact ⟨j,a,by omega,c⟩

variable {F : Field (q+1) d} {s : Word d}

/-- A wrong shown letter is seen at the check row before or after it. -/
theorem checked {n i : ℕ} (hM : 4 ≤ M) (lo : i*g ≤ n) (hi : n < i*g+g) (ok : ∀ j, i*g ≤ j → j < i*g+g → legal m Tr w x j)
    (slow : count m Tr w x (i*g) (i*g+(M-3)*g) < 2^m) (b : bad F s w n x) :
    bad F s w (i*g) x ∨ bad F s w ((i+1)*g) x := by
  by_contra no
  push Not at no
  obtain ⟨n1,n2⟩ := no
  rw [show (i+1)*g = i*g+g by ring] at n2
  unfold bad at b n1 n2
  push Not at n1 n2
  obtain ⟨j,a1,a2,a3,a4⟩ := wrap_between lo (fun j a b => ok j a (by omega)) (fun e => b (by rw [← e]; exact n1))
  obtain ⟨k,b1,b2,b3,b4⟩ := wrap_between hi.le (fun j a b => ok j (by omega) b) (fun e => b (by rw [e]; exact n2))
  have h := hand_most (u := j+1) (n := k) (by omega) (fun j a b => ok j (by omega) (by omega))
  rw [hand_tick a3,ite_eq_left a4] at h
  have c : count m Tr w x (j+1) (k+1) ≤ count m Tr w x (i*g) (i*g+(M-3)*g) := by
    have : g ≤ (M-3)*g := Nat.le_mul_of_pos_left _ (by omega)
    exact count_mono (by omega) (by omega)
  rw [count_succ (by omega),ite_eq_left b3] at c
  omega

/-- The copies are those made at the last move from position 0. -/
theorem copied {u n : ℕ} (l : u ≤ n) (ok : ∀ j, u ≤ j → j < n → legal m Tr w x j)
    (some : ∃ j, u ≤ j ∧ j < n ∧ tick (moves m Tr) x j w ∧ hand m (w j x) = 0) :
    ∃ j, u ≤ j ∧ j < n ∧ (code m (w n x)).2.2 = (out m (w j (x-1)),out m (w j (x+1))) := by
  induction n, l using Nat.le_induction with
  | base => obtain ⟨j,_⟩ := some; omega
  | succ n l ih =>
    by_cases t : tick (moves m Tr) x n w
    · obtain ⟨i,e⟩ := id t
      have st := store_move (m := m) (Tr := Tr) (localRow line w n x) i
      rw [← e,center,(sides n).1,(sides n).2] at st
      by_cases z : hand m (w n x) = 0
      · exact ⟨n,l,by omega,by rw [st,ite_eq_left z]⟩
      obtain ⟨j,a,b,c,z'⟩ := some
      have : j ≠ n := by rintro rfl; exact z z'
      obtain ⟨j,a,b,c⟩ := ih (fun j a b => ok j a (by omega)) ⟨j,a,by omega,c,z'⟩
      exact ⟨j,a,by omega,by rw [st,ite_eq_right z,c]⟩
    · obtain ⟨j,a,b,c,z'⟩ := some
      have : j ≠ n := by rintro rfl; exact t c
      obtain ⟨j,a,b,c⟩ := ih (fun j a b => ok j a (by omega)) ⟨j,a,by omega,c,z'⟩
      exact ⟨j,a,by omega,by rw [(ok n l (by omega)).resolve_right t,c]⟩

theorem tile_near {a b r c : ℕ} (r0 : 0 < r) (h : a ≤ b+c*r) : a/r ≤ b/r+c := by
  rw [← Nat.add_mul_div_right _ _ r0]; exact Nat.div_le_div_right h

/-- **Close to a tainted place there is a dirty tile or a wrong letter at a check row.** -/
theorem uncovered (hM : 16000004 ≤ M) (hg : 0 < g) {n : ℕ} (late : 3*rows M g ≤ n) (h : tainted F s w n x) :
    (∃ y K, dirtyAt Tr M g w y K ∧ near 5 (tileOf M g x n) (y,(K:ℤ))) ∨
    ∃ y i, bad F s w (i*g) y ∧ near 5 (tileOf M g x n) (tileOf M g y (i*g)) := by
  by_contra no
  push Not at no
  obtain ⟨clean,none⟩ := no
  have r0 : 0 < rows M g := Nat.mul_pos (by omega) hg
  have rg : 20*g ≤ rows M g := Nat.mul_le_mul_right _ (by omega)
  have r3 : (M+3)*g+g = rows M g := by unfold rows; ring
  have near_ {y : ℤ} {k : ℕ} (hy : |x-y| ≤ 2) (a : n ≤ k+2*rows M g) (b : k ≤ n+rows M g) :
      near 5 (tileOf M g x n) (y,((k/rows M g:ℕ):ℤ)) := by
    have c1 := tile_near r0 a
    have c2 := tile_near r0 (show k ≤ n+1*rows M g by omega)
    refine ⟨hy.trans (by norm_num),?_⟩
    change |((n/rows M g:ℕ):ℤ)-((k/rows M g:ℕ):ℤ)| ≤ 5
    rw [abs_le]; omega
  have ok {y : ℤ} (hy : |x-y| ≤ 2) (j : ℕ) (a : n ≤ j+2*rows M g) (b : j ≤ n+rows M g) : legal m Tr w y j := by
    by_contra l
    refine clean y (j/rows M g) (.inr (.inr (.inr ⟨j,Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,?_⟩,l⟩))) (near_ hy a b)
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) r0
  have part (i : ℕ) : i ∈ Finset.Ico (i*g/rows M g*(M+4)) ((i*g/rows M g+1)*(M+4)) := by
    have : i*g/rows M g = i/(M+4) := Nat.mul_div_mul_right _ _ hg
    rw [this]
    exact Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)⟩
  have slow {y : ℤ} (hy : |x-y| ≤ 2) (i : ℕ) (a : n ≤ i*g+2*rows M g) (b : i*g ≤ n+rows M g) :
      count m Tr w y (i*g) (i*g+(M-3)*g) < 2^m := by
    by_contra l
    exact clean y (i*g/rows M g) (.inl ⟨i,part i,not_lt.mp l⟩) (near_ hy a b)
  have row (k : ℕ) : k/g*g ≤ k ∧ k < k/g*g+g :=
    ⟨Nat.div_mul_le_self _ _,by rw [← Nat.succ_mul]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hg⟩
  have shown {y : ℤ} (hy : |x-y| ≤ 2) (k : ℕ) (a : n+g ≤ k+2*rows M g) (b : k ≤ n) : ¬bad F s w k y := by
    intro e
    obtain ⟨c1,c2⟩ := row k
    rcases checked (by omega) c1 c2 (fun j p q => ok hy j (by omega) (by omega)) (slow hy _ (by omega) (by omega)) e with h|h
    · exact none y _ h (near_ hy (by omega) (by omega))
    · exact none y _ h (near_ hy (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
  have x0 : |x-x| ≤ 2 := by simp
  have copy (h : (code m (w n x)).2.2.1 ≠ (code m (w n x)).2.2.1 ∨ read F (code m (w n x)).2.2.1 ≠ s ∨ read F (code m (w n x)).2.2.2 ≠ s) : False := by
    replace h := h.resolve_left (fun h => h rfl)
    -- the window of (M+3)g rows which ends at the check row before n
    obtain ⟨c1,c2⟩ := row n
    have big : M+3 ≤ n/g := by
      rw [Nat.le_div_iff_mul_le hg]; omega
    set i := n/g-(M+3) with hi
    have e : i*g+(M+3)*g = n/g*g := by rw [← Nat.add_mul]; congr 1; omega
    have moves_ : 2^m ≤ count m Tr w x (i*g) (i*g+(M+3)*g) := by
      by_contra l
      exact clean x (i*g/rows M g) (.inr (.inl ⟨i,part i,not_le.mp l⟩)) (near_ x0 (by omega) (by omega))
    have some : ∃ j, i*g ≤ j ∧ j < n ∧ tick (moves m Tr) x j w ∧ hand m (w j x) = 0 := by
      by_contra no
      push Not at no
      have := few_moves (u := i*g) (n := i*g+(M+3)*g) (by omega) (fun j a b => ok x0 j (by omega) (by omega))
        (fun j a b c => no j a (by omega) c.1 c.2)
      omega
    obtain ⟨j,a,b,c⟩ := copied (by omega) (fun j a b => ok x0 j (by omega) (by omega)) some
    rw [c] at h
    rcases h with h|h
    · exact shown (y := x-1) (by simp) j (by omega) b.le h
    · exact shown (y := x+1) (by simp) j (by omega) b.le h
  rcases h with h|h
  · exact shown x0 n (by omega) le_rfl h
  · exact copy (.inr h)

/-- The trace of a tainted place. -/
theorem traced (pass : Passes Tr F) {a : Word (q+1)} (ha : read F a = s) (start : ∀ y, w 0 y = init m a) (N : ℕ) :
    ∀ x, tainted F s w N x → ∃ (k : ℕ) (z : ℕ → ℤ), z 0 = x ∧ k < N ∧ (∀ i, |z i-z (i+1)| ≤ 1) ∧
      (∀ i ≤ k, tainted F s w (N-i) (z i)) ∧ ¬legal m Tr w (z k) (N-(k+1)) := by
  induction N with
  | zero =>
    intro x h
    exfalso
    unfold tainted bad out at h
    rw [start x] at h
    simp only [Machine.init,Equiv.apply_symm_apply,ha,ne_eq,not_true_eq_false,or_self] at h
  | succ N ih =>
    intro x h
    by_cases l : legal m Tr w x N
    swap
    · exact ⟨0,fun _ => x,rfl,by omega,by simp,fun i hi => by rw [Nat.le_zero.mp hi]; exact h,by simpa using l⟩
    obtain ⟨y,hy,ty⟩ : ∃ y, |x-y| ≤ 1 ∧ tainted F s w N y := by
      rcases back_step pass l h with h|⟨_,_,_,_,h|h⟩
      · exact ⟨x,by simp,h⟩
      · exact ⟨x-1,by simp,h.tainted⟩
      · exact ⟨x+1,by simp,h.tainted⟩
    obtain ⟨k,z,z0,kN,st,ta,il⟩ := ih y ty
    refine ⟨k+1,fun i => Nat.casesOn i x z,rfl,by omega,?_,?_,?_⟩
    · rintro (_|i)
      · change |x-z 0| ≤ 1; rwa [z0]
      · exact st i
    · rintro (_|i) hi
      · exact h
      · have := ta i (by omega)
        rwa [show N+1-(i+1) = N-i by omega]
    · rwa [show N+1-(k+1+1) = N-(k+1) by omega]

theorem rho_mono (S : Scale) {i j : ℕ} (h : i ≤ j) : S.rho i ≤ S.rho j := monotone_nat_of_le_succ S.grow h

/-- **The trace is paid.** The box has radius L, and rank J has a path length below L. If all wrong letters at check
rows of the box are explained, then either a tree of rank at least J stands near the last tile,
or an illegal move stands at a distance paid by the rank of a tree near the last tile. -/
theorem paid (pass : Passes Tr F) (hM : 16000004 ≤ M) (hg : 0 < g) {a : Word (q+1)} (ha : read F a = s) (start : ∀ y, w 0 y = init m a)
    (S : Scale) (r0 : 100 ≤ S.r 0) (hw : S.w = 1) {N L J : ℕ} (hJ : S.rho J+1 ≤ L) (deep : L+20 ≤ N/rows M g)
    (cov : ∀ y i, near (L+5) (tileOf M g x N) (tileOf M g y (i*g)) → bad F s w (i*g) y →
      ∀ z, near 50 (tileOf M g y (i*g)) z → Explained S clash (Dirty Tr M g w) z)
    (h : bad F s w N x) :
    (∃ j p A, J ≤ j ∧ Tree S clash (Dirty Tr M g w) j p A ∧ near (S.rho j+S.r j) (tileOf M g x N) p) ∨
    ∃ j p A y n, Tree S clash (Dirty Tr M g w) j p A ∧ near (S.rho j+S.r j) (tileOf M g x N) p ∧
      ¬legal m Tr w y n ∧ near (S.rho (j+1)+1) (tileOf M g x N) (tileOf M g y n) := by
  have u0 : 0 < rows M g := Nat.mul_pos (by omega) hg
  obtain ⟨k,z,z0,kN,st,ta,il⟩ := traced pass ha start N x h.tainted
  let Z (i : ℕ) : Tile := tileOf M g (z i) (N-i)
  have Z0 : Z 0 = tileOf M g x N := by simp only [Z,z0]; rfl
  have down (n : ℕ) : (n-1)/rows M g ≤ n/rows M g ∧ n/rows M g ≤ (n-1)/rows M g+1 :=
    ⟨Nat.div_le_div_right (by omega),tile_near u0 (by omega)⟩
  have step1 (y y' : ℤ) (n : ℕ) (e : |y-y'| ≤ 1) : near 1 (tileOf M g y n) (tileOf M g y' (n-1)) := by
    refine ⟨by exact_mod_cast e,?_⟩
    have := down n
    change |((n/rows M g:ℕ):ℤ)-(((n-1)/rows M g:ℕ):ℤ)| ≤ ((1:ℕ):ℤ)
    rw [abs_le]; omega
  have step (i) : near 1 (Z i) (Z (i+1)) := by
    have := step1 (z i) (z (i+1)) (N-i) (st i)
    rwa [show N-i-1 = N-(i+1) by omega] at this
  have expl (i) (ik : i ≤ k) (inbox : near L (Z 0) (Z i)) : Explained S clash (Dirty Tr M g w) (Z i) := by
    have late : 3*rows M g ≤ N-i := by
      rw [Z0] at inbox
      have := inbox.2
      change |((N/rows M g:ℕ):ℤ)-(((N-i)/rows M g:ℕ):ℤ)| ≤ _ at this
      rw [abs_le] at this
      rw [← Nat.le_div_iff_mul_le u0]; omega
    rcases uncovered hM hg late (ta i ik) with ⟨y,K,d,nr⟩|⟨y,i',b,nr⟩
    · have nr : near 5 (Z i) (y,(K:ℤ)) := nr
      have D : ((y,(K:ℤ)) : Tile) ∈ Dirty Tr M g w := ⟨K,rfl,d⟩
      exact ⟨0,(y,(K:ℤ)),{(y,(K:ℤ))},Tree.leaf _ D,nr.mono (by omega)⟩
    · have q : near (L+5) (Z 0) (tileOf M g y (i'*g)) := near.trans (q := Z i) inbox nr
      rw [Z0] at q
      have q' : near 5 (tileOf M g y (i'*g)) (Z i) := near.symm (p := Z i) nr
      exact cov y i' q b (Z i) (q'.mono (by norm_num))
  have loc : ∀ a b, clash a b → near S.w a b := by rw [hw]; exact clash_near
  rw [← Z0]
  by_cases all : ∀ i ≤ k, near L (Z 0) (Z i)
  · right
    have ex : ∃ J, near (S.rho J) (Z 0) (Z k) := by
      refine ⟨L,(all k le_rfl).mono ?_⟩
      have : ∀ j, j ≤ S.rho j := by
        intro j
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih => have := S.rho_step j; omega
      exact this L
    have fin (J) (e : near (S.rho (J+1)) (Z 0) (Z k)) (f : J = 0 ∨ ¬near (S.rho J) (Z 0) (Z k)) :
        ∃ j p A y n, Tree S clash (Dirty Tr M g w) j p A ∧ near (S.rho j+S.r j) (Z 0) p ∧
          ¬legal m Tr w y n ∧ near (S.rho (j+1)+1) (Z 0) (tileOf M g y n) := by
      obtain ⟨j,p,A,hj,t,n⟩ := confined loc Z step k J 0 (Nat.zero_le _) (fun i _ hi => expl i hi (all i hi)) f
      have l : near 1 (Z k) (tileOf M g (z k) (N-(k+1))) := by
        have := step1 (z k) (z k) (N-k) (by simp)
        rwa [show N-k-1 = N-(k+1) by omega] at this
      exact ⟨j,p,A,z k,N-(k+1),t,n.mono (by have := rho_mono S hj; omega),il,
        (e.trans l).mono (by have := rho_mono S (show J+1 ≤ j+1 by omega); omega)⟩
    rcases e : Nat.find ex with _|J'
    · exact fin 0 ((e ▸ Nat.find_spec ex).mono (S.grow 0)) (.inl rfl)
    · exact fin J' (e ▸ Nat.find_spec ex) (.inr (Nat.find_min ex (by omega)))
  · left
    push Not at all
    set i := Nat.find all with hi
    obtain ⟨ik,far⟩ := Nat.find_spec all
    rw [← hi] at ik far
    have i0 : i ≠ 0 := by rintro e; rw [e] at far; exact far (near_refl _ _)
    have before (l) (h : l < i) : near L (Z 0) (Z l) := by
      by_contra n
      exact Nat.find_min all h ⟨by omega,n⟩
    obtain ⟨j,p,A,hj,t,n⟩ := confined loc Z step (i-1) J 0 (Nat.zero_le _) (fun l _ hl => expl l (by omega) (before l (by omega)))
      (.inr fun e => far ((e.trans (by have := step (i-1); rwa [show i-1+1 = i by omega] at this)).mono hJ))
    exact ⟨j,p,A,hj,t,n.mono (by have := rho_mono S hj; omega)⟩

end
end Strong32
#print axioms Strong32.uncovered
#print axioms Strong32.paid
