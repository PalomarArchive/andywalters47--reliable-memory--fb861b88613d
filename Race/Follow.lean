module

public import Race.Group

/-! §21.11, the combinatorial half of "a shown size is near a real one" under the corrected contest.
A *stage* of a home runs from one recount to the next. `lost i t` says that by time t the home has not
kept what it showed at that recount. The laws below are what the machine has to supply: who cuts has
more digits, or as many and the bit; nobody cuts in the last part of a stage; an uncut home counts at
least as much again. From them alone: a home is never lost without a trace. Near it, at a distance
bounded by its own scale, stands an uncut home with at least as many digits. Time is measured in units
of the shortest part of a stage, divided by the scale `2^digits`. -/

@[expose] public section

namespace Gacs.Paper.Race.Follow

structure Homes (ι : Type) where
  real : ι → Prop
  site : ι → ℝ
  reach : ι → ℝ
  dig : ι → ℕ
  bit : ι → Bool
  start : ι → ℝ
  stop : ι → ℝ
  lost : ι → ℝ → Prop

variable {ι : Type} (h : Homes ι)

/-- More digits, or as many and the better bit. -/
def Homes.above (i j : ι) : Prop :=
  h.dig i < h.dig j ∨ h.dig i = h.dig j ∧ h.bit i = false ∧ h.bit j = true

/-- The laws, for homes at sites in `inside` and stages which start after T₀. No stage is longer than `q` units. -/
structure Laws (q : ℕ) (inside : ℝ → Prop) (T₀ T₁ : ℝ) : Prop where
  arm : ∀ i, h.real i → 0 ≤ h.reach i ∧ h.reach i ≤ 2^h.dig i
  long : ∀ i, h.real i → 2^h.dig i ≤ h.stop i - h.start i
  short : ∀ i, h.real i → h.stop i - h.start i ≤ q*2^h.dig i
  cut : ∀ i, h.real i → inside (h.site i) → T₀ ≤ h.start i → ∀ t, h.start i ≤ t → t ≤ h.stop i → t ≤ T₁ →
    h.lost i t → ∃ j u, h.real j ∧ u ≤ t ∧ h.start i ≤ u+q*2^h.dig i ∧ h.start j ≤ u ∧
      u+2^h.dig j ≤ h.stop j ∧ |h.site i-h.site j| ≤ h.reach i+h.reach j ∧
      (u ≤ h.start i ∧ h.dig i < h.dig j ∨ h.start i < u ∧ h.above i j)
  next : ∀ i, h.real i → inside (h.site i) → T₀ ≤ h.start i → h.stop i ≤ T₁ → ¬h.lost i (h.stop i) →
    ∃ j, h.real j ∧ h.site j = h.site i ∧ h.start j = h.stop i ∧ h.dig i ≤ h.dig j ∧ ¬h.lost j (h.start j)

variable {h} {q : ℕ} {inside : ℝ → Prop} {T₀ T₁ : ℝ}

/-- The constants: number of restarts at one scale, and the two distances. -/
def rests (q : ℕ) : ℕ := 5*q
def slack (q : ℕ) : ℕ := 10*q+5
def spread (q : ℕ) : ℕ := 20*q+8

/-- What following a home up to time t gives, below a cap c on the digits. -/
def Found (h : Homes ι) (q c k : ℕ) (x t : ℝ) : Prop :=
  (∃ j, h.real j ∧ k ≤ h.dig j ∧ h.dig j ≤ c ∧ h.start j ≤ t ∧ t ≤ h.stop j ∧ ¬h.lost j t ∧
    |h.site j-x| ≤ spread q*2^h.dig j) ∨
  ∃ j, h.real j ∧ c < h.dig j ∧ h.start j ≤ t ∧ t ≤ h.start j+5*q*2^h.dig j ∧
    |h.site j-x| ≤ spread q*2^c+h.reach j

theorem Found.weaken {c k l : ℕ} {x t : ℝ} (f : Found h q c l x t) (le : k ≤ l) : Found h q c k x t :=
  f.imp (fun ⟨j,a,b,d⟩ => ⟨j,a,le.trans b,d⟩) id

/-- The state of the induction: a home of this scale, not too far from x and not too early. -/
structure At (h : Homes ι) (q c k : ℕ) (T₀ x : ℝ) (e : ℝ) (i : ι) : Prop where
  real : h.real i
  dig : h.dig i = k
  near : |h.site i-x| ≤ e*2^k
  late : T₀+5*q*(2^c-2^k)+q*2^k ≤ h.start i

theorem two_pow {k l : ℕ} (lt : k < l) : 2*(2:ℝ)^k ≤ 2^l := by
  calc 2*(2:ℝ)^k = 2^(k+1) := by ring
    _ ≤ 2^l := pow_le_pow_right₀ (by norm_num) lt

variable (law : Laws h q inside T₀ T₁) {c : ℕ} {x : ℝ}
  (room : ∀ y, |y-x| ≤ spread q*2^c → inside y)

section
include room
theorem At.covered {k : ℕ} {e : ℝ} {i : ι} (a : At h q c k T₀ x e i) (kc : k ≤ c)
    (le : e ≤ spread q) : inside (h.site i) := by
  apply room
  refine a.near.trans ?_
  have : (2:ℝ)^k ≤ 2^c := pow_le_pow_right₀ (by norm_num) kc
  exact mul_le_mul le this (by positivity) (by positivity)

omit room in
theorem At.from₀ {k : ℕ} {e : ℝ} {i : ι} (a : At h q c k T₀ x e i) (kc : k ≤ c) : T₀ ≤ h.start i := by
  have : (2:ℝ)^k ≤ 2^c := pow_le_pow_right₀ (by norm_num) kc
  have z : (0:ℝ) ≤ q*2^k := by positivity
  have w : (0:ℝ) ≤ q*(2^c-2^k) := mul_nonneg (by positivity) (by linarith)
  have := a.late
  linarith

include law
omit room in
/-- Going up in digits: the new home is again in the state, with the slack of its own larger scale. -/
theorem rise {k : ℕ} (kc : k ≤ c) {t : ℝ}
    (up : ∀ l, k < l → l ≤ c → ∀ j, At h q c l T₀ x (slack q) j → h.start j ≤ t →
      t ≤ h.start j+5*q*2^l → Found h q c l x t)
    {j : ι} {u : ℝ} (rj : h.real j) (more : k < h.dig j) (sj : h.start j ≤ u) (uj : u ≤ h.stop j)
    (ut : u ≤ t) (tu : t ≤ u+7*q*2^k) (y : ℝ) (hy : |y-x| ≤ (20*q+7:ℝ)*2^k)
    (d : |y-h.site j| ≤ 2^k+h.reach j)
    (late : T₀+5*q*(2^c-2^k)-q*2^k ≤ u) : Found h q c k x t := by
  have p2 := two_pow more
  have pk : (0:ℝ) < 2^k := by positivity
  have qk : (0:ℝ) ≤ q*2^k := by positivity
  have q2 : 2*(q*(2:ℝ)^k) ≤ q*2^h.dig j := by
    have := mul_le_mul_of_nonneg_left p2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  have sh := law.short j rj
  have am := law.arm j rj
  have tri : |h.site j-x| ≤ |y-h.site j|+|y-x| := by
    have := abs_sub_le (h.site j) y x
    rwa [abs_sub_comm (h.site j) y] at this
  by_cases cap : h.dig j ≤ c
  · refine Found.weaken (up _ more cap j ⟨rj,rfl,?_,?_⟩ (sj.trans ut) (by linarith)) more.le
    · unfold slack; push_cast; linarith
    · linarith
  · refine Or.inr ⟨j,rj,lt_of_not_ge cap,sj.trans ut,by linarith,?_⟩
    have kc' : (2:ℝ)^k ≤ 2^c := pow_le_pow_right₀ (by norm_num) kc
    have qc : (q:ℝ)*2^k ≤ q*2^c := mul_le_mul_of_nonneg_left kc' (Nat.cast_nonneg _)
    unfold spread; push_cast; linarith

/-- One scale: at most `n` more restarts, with one step from bit 0 to bit 1 before each. -/
theorem level {k : ℕ} (kc : k ≤ c) {t : ℝ} (t₁ : t ≤ T₁)
    (up : ∀ l, k < l → l ≤ c → ∀ j, At h q c l T₀ x (slack q) j → h.start j ≤ t →
      t ≤ h.start j+5*q*2^l → Found h q c l x t) :
    ∀ n : ℕ, n ≤ rests q → ∀ i, At h q c k T₀ x (slack q+2*(rests q-n:ℝ)) i → ¬h.lost i (h.start i) →
      h.start i ≤ t → t ≤ h.start i+n*2^k → Found h q c k x t := by
  intro n
  induction n with
  | zero =>
    intro _ i a whole early late
    have e : t = h.start i := le_antisymm (by simpa using late) early
    subst e
    have lg := law.long i a.real
    have pk : (0:ℝ) < 2^h.dig i := by positivity
    refine Or.inl ⟨i,a.real,a.dig.ge,a.dig.trans_le kc,le_rfl,by linarith,whole,?_⟩
    have near := a.near
    rw [a.dig]
    refine near.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold slack rests spread; push_cast; linarith
  | succ n ih =>
    intro nle i a whole early late
    have nq : (n:ℝ)+1 ≤ 5*q := by have := nle; unfold rests at this; exact_mod_cast this
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have pk : (0:ℝ) < 2^k := by positivity
    have qk : (0:ℝ) ≤ q*2^k := by positivity
    have kc' : (2:ℝ)^k ≤ 2^c := pow_le_pow_right₀ (by norm_num) kc
    have qc : (0:ℝ) ≤ q*(2^c-2^k) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have nk : ((n:ℝ)+1)*2^k ≤ 5*(q*2^k) := by
      have := mul_le_mul_of_nonneg_right nq pk.le
      linarith
    have near : |h.site i-x| ≤ (20*q+5-2*(n+1):ℝ)*2^k := by
      have := a.near
      unfold slack rests at this
      push_cast at this
      convert this using 2
      ring
    have nk0 : (0:ℝ) ≤ n*2^k := by positivity
    have li := law.long i a.real
    have si := law.short i a.real
    have ai := law.arm i a.real
    rw [a.dig] at li si ai
    have lateAt := a.late
    push_cast at late
    have insideOf (z : ℝ) (hz : |z-x| ≤ (20*q+7:ℝ)*2^k) : inside z := by
      apply room
      refine hz.trans ((mul_le_mul_of_nonneg_left kc' (by positivity)).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      unfold spread; push_cast; linarith
    have hi : inside (h.site i) := insideOf _ (near.trans (by nlinarith))
    have fi : T₀ ≤ h.start i := by linarith
    -- the stage after an uncut one
    have again (i' : ι) (ri : h.real i') (di : h.dig i' = k) (ni : |h.site i'-x| ≤ (20*q+5-2*n:ℝ)*2^k)
        (fi' : T₀ ≤ h.start i') (st : h.start i+2^k ≤ h.stop i') (tt : h.stop i' < t)
        (safe : ¬h.lost i' (h.stop i')) : Found h q c k x t := by
      obtain ⟨j,rj,sj,tj,dj,wj⟩ := law.next i' ri (insideOf _ (ni.trans (by nlinarith))) fi' (tt.le.trans t₁) safe
      rw [di] at dj
      rcases Nat.eq_or_lt_of_le dj with e | more
      · refine ih (Nat.le_of_succ_le nle) j ⟨rj,e.symm,?_,?_⟩ wj (by linarith) (by linarith)
        · rw [sj]
          unfold slack rests
          push_cast
          convert ni using 2
          ring
        · linarith
      · have lj := law.long j rj
        have aj := law.arm j rj
        have pj : (0:ℝ) < 2^h.dig j := by positivity
        refine rise law kc up rj more le_rfl (by linarith) (by linarith) (by linarith)
          (h.site i') (ni.trans (by nlinarith)) ?_ (by linarith)
        rw [sj,sub_self,abs_zero]
        linarith
    let s := min t (h.stop i)
    have s1 : h.start i ≤ s := le_min early (by linarith)
    by_cases lost : h.lost i s
    · obtain ⟨j,u,rj,us,back,sj,uj,d,which⟩ := law.cut i a.real hi fi s s1 (min_le_right _ _)
        ((min_le_left _ _).trans t₁) lost
      have ut : u ≤ t := us.trans (min_le_left _ _)
      rw [a.dig] at back
      have aj := law.arm j rj
      have lj := law.long j rj
      have shj := law.short j rj
      have pj : (0:ℝ) < 2^h.dig j := by positivity
      have d' : |h.site i-h.site j| ≤ 2^k+h.reach j := by linarith
      by_cases more : k < h.dig j
      · exact rise law kc up rj more sj (by linarith) ut (by linarith) (h.site i)
          (near.trans (by nlinarith)) d' (by linarith)
      -- the same scale: the taker has bit 1
      have same : h.start i < u ∧ h.dig j = k ∧ h.bit j = true := by
        rcases which with ⟨_,m⟩ | ⟨l,m | ⟨e,_,b⟩⟩
        · rw [a.dig] at m; exact absurd m more
        · rw [a.dig] at m; exact absurd m more
        · exact ⟨l,by rw [← e,a.dig],b⟩
      obtain ⟨su,dj,bj⟩ := same
      rw [dj] at uj aj lj shj
      have tri : |h.site j-x| ≤ |h.site i-h.site j|+|h.site i-x| := by
        have := abs_sub_le (h.site j) (h.site i) x
        rwa [abs_sub_comm (h.site j) (h.site i)] at this
      have nj : |h.site j-x| ≤ (20*q+5-2*n:ℝ)*2^k := by linarith
      have nj' : |h.site j-x| ≤ (20*q+7:ℝ)*2^k := nj.trans (by nlinarith)
      have fj : T₀ ≤ h.start j := by linarith
      let s' := min t (h.stop j)
      have s2 : u ≤ s' := le_min ut (by linarith)
      by_cases lost' : h.lost j s'
      · obtain ⟨r,v,rr,vs,back',sr,vr,dr,which'⟩ := law.cut j rj (insideOf _ nj') fj s' (sj.trans s2)
          (min_le_right _ _) ((min_le_left _ _).trans t₁) lost'
        have ar := law.arm r rr
        have pr : (0:ℝ) < 2^h.dig r := by positivity
        rw [dj] at back'
        have more' : k < h.dig r := by
          rcases which' with ⟨_,m⟩ | ⟨_,m | ⟨_,b,_⟩⟩
          · rwa [dj] at m
          · rwa [dj] at m
          · rw [bj] at b; exact absurd b (by decide)
        exact rise law kc up rr more' sr (by linarith) (vs.trans (min_le_left _ _)) (by linarith)
          (h.site j) nj' (by linarith) (by linarith)
      · by_cases fin : t ≤ h.stop j
        · have e : s' = t := min_eq_left fin
          rw [e] at lost'
          refine Or.inl ⟨j,rj,dj.ge,dj.trans_le kc,sj.trans ut,fin,lost',?_⟩
          rw [dj]
          refine nj'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          unfold spread; push_cast; linarith
        · have e : s' = h.stop j := min_eq_right (le_of_not_ge fin)
          rw [e] at lost'
          exact again j rj dj nj fj (by linarith) (lt_of_not_ge fin) lost'
    · by_cases fin : t ≤ h.stop i
      · have e : s = t := min_eq_left fin
        rw [e] at lost
        refine Or.inl ⟨i,a.real,a.dig.ge,a.dig.trans_le kc,early,fin,lost,?_⟩
        rw [a.dig]
        refine near.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        unfold spread; push_cast; linarith
      · have e : s = h.stop i := min_eq_right (le_of_not_ge fin)
        rw [e] at lost
        exact again i a.real a.dig (near.trans (by nlinarith)) fi (by linarith) (lt_of_not_ge fin) lost

/-- A home which has shown k digits can be followed for `5q` units of its scale, whether or not it was
whole at its recount: up to any later date in that span an uncut home with at least k digits stands
within `spread q` of its own scale, or before that a home with more than c digits came near. -/
theorem follow {t : ℝ} (t₁ : t ≤ T₁) : ∀ m k : ℕ, c-k = m → k ≤ c → ∀ i,
    At h q c k T₀ x (slack q) i → h.start i ≤ t → t ≤ h.start i+5*q*2^k → Found h q c k x t := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hm kc i a early late
    have up : ∀ l, k < l → l ≤ c → ∀ j, At h q c l T₀ x (slack q) j → h.start j ≤ t →
        t ≤ h.start j+5*q*2^l → Found h q c l x t :=
      fun l kl lc j b e f => ih (c-l) (by omega) l rfl lc j b e f
    have pk : (0:ℝ) < 2^k := by positivity
    have qk : (0:ℝ) ≤ q*2^k := by positivity
    have kc' : (2:ℝ)^k ≤ 2^c := pow_le_pow_right₀ (by norm_num) kc
    have qc : (0:ℝ) ≤ q*(2^c-2^k) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have li := law.long i a.real
    rw [a.dig] at li
    have near := a.near
    unfold slack at near; push_cast at near
    have lateAt := a.late
    by_cases whole : h.lost i (h.start i)
    · obtain ⟨j,u,rj,us,back,sj,uj,d,which⟩ := law.cut i a.real
        (a.covered room kc (by unfold slack spread; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]))
        (a.from₀ kc) _ le_rfl (by linarith) (early.trans t₁) whole
      have ai := law.arm i a.real
      rw [a.dig] at ai back
      have more : k < h.dig j := by
        rcases which with ⟨_,m⟩ | ⟨l,_⟩
        · rwa [a.dig] at m
        · exact absurd us (not_le.mpr l)
      have pj : (0:ℝ) < 2^h.dig j := by positivity
      exact rise law kc up rj more sj (by linarith) (us.trans early) (by linarith) (h.site i)
        (near.trans (by nlinarith)) (by linarith) (by linarith)
    · refine level law room kc t₁ up (rests q) le_rfl i ⟨a.real,a.dig,?_,a.late⟩ whole early ?_
      · simpa using a.near
      · unfold rests; push_cast; exact late
end

end Gacs.Paper.Race.Follow
#print axioms Gacs.Paper.Race.Follow.follow
