module

public import Race.Own

/-! §§13.2, 15.6, 15.12. The home turns into a colony from its center to its ends. The statements at one date and their simple rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {c x y w : ℤ} {d r : Bool} {β : Option Bool} {p n N m v u s b a k j : ℕ}

/-- The record of x is written anew at the date v+1. -/
def Wr (e : Round g) (c x : ℤ) (v : ℕ) : Prop :=
  e.j.h (body e.j c (center e.j.s + x)) (↑(v+1:ℕ)) ≠ e.j.h (body e.j c (center e.j.s + x)) v

/-- A germ which waits for the next cell toward the center. -/
structure Rest (e : Round g) (c : ℤ) (d : Bool) (β : Option Bool) (x : ℤ) (v : ℕ) : Prop where
  good : Good e c d β x v
  age : (at' e c x v).core.val.age.val = e.j.s.U-2
  wait : (at' e c x v).marchWait.val = 2
  timer : 255 ≤ Fourteen.left (at' e c x v).death

/-- The home at the date n at which its center has ended its last wait, and what is known of the dates up to N. -/
structure Eve (e : Round g) (c : ℤ) (d : Bool) (β : Option Bool) (p n N : ℕ) : Prop where
  seed : Seeded
  home : housed e c
  before : (p:Time) ≤ e.stop
  from₀ : p+hi e.j ≤ n
  old : ∀ v, p ≤ v → v ≤ n → Shape e c v
  start : ∀ x, spot e x → Good e c d β x n
  rest : ∀ x, spot e x → x ≠ 0 → Rest e c d β x n
  pass : ∀ (x : ℤ) (m v : ℕ), spot e x → x ≠ 0 → p ≤ m → m < n → n < m+hi e.j → at' e c x m = at' e c x n → (v:Time) ≤ byFinish (installed g).plan e.j.n →
    Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v) → Rest e c d β x v
  zero : (at' e c 0 n).core.val.age.val = e.j.s.U-2 ∧ (at' e c 0 n).marchWait.val = 1 ∧ 255 ≤ Fourteen.left (at' e c 0 n).death
  first : ∀ m, p ≤ m → m < n → at' e c 0 m ≠ at' e c 0 n
  fine : (N:Time) ≤ byFinish (installed g).plan e.j.n
  dusk : ((n+7*(e.j.s.Q+1)*hi e.j:ℕ):Time) ≤ dusk e
  span : N ≤ n+(7*(e.j.s.Q+1)+900000000002)*hi e.j
  wide : 160000000000000000 ≤ e.j.s.Q
  paid : 2*e.j.s.high ≤ e.stop
  far : e.stop + ((2000*e.j.s.Q*hi e.j:ℕ):Time) ≤ n

/-- The number k of the calls of x since s is paid by the time. -/
def Count (e : Round g) (c x : ℤ) (s v k : ℕ) : Prop :=
  k = 0 ∨ ∃ w, s ≤ w ∧ w < v ∧ Wr e c x w ∧ s+(k-1)*⌈e.j.s.low⌉₊ ≤ w

theorem ratio (e : Round g) : 2*hi e.j ≤ 3*⌈e.j.s.low⌉₊ := by
  have a := (limits e.j.s).2.2.2.2
  rw [hi_eq] at a
  have : e.j.s.low ≤ ((⌈e.j.s.low⌉₊:ℕ):Time) := Nat.le_ceil _
  have := a.trans (mul_le_mul_of_nonneg_left this zero_le)
  exact_mod_cast this

theorem hiPos (e : Round g) : 0 < hi e.j := by
  have := (limits e.j.s).2.2.1.trans_le (limits e.j.s).2.2.2.1
  exact (Nat.cast_pos (α:=Time)).mp this

theorem Count.le (h : Count e c x s v k) (t : v ≤ s+j*hi e.j) : 2*k ≤ 3*j+2 := by
  rcases h with h|⟨w,_,b,_,q⟩
  · omega
  have r := ratio e
  have a1 : (k-1)*⌈e.j.s.low⌉₊ < j*hi e.j := by omega
  have a2 : j*(2*hi e.j) ≤ j*(3*⌈e.j.s.low⌉₊) := Nat.mul_le_mul_left _ r
  have a3 : (2*(k-1))*⌈e.j.s.low⌉₊ < (3*j)*⌈e.j.s.low⌉₊ := by
    calc (2*(k-1))*⌈e.j.s.low⌉₊ = 2*((k-1)*⌈e.j.s.low⌉₊) := by ring
      _ < 2*(j*hi e.j) := by omega
      _ = j*(2*hi e.j) := by ring
      _ ≤ j*(3*⌈e.j.s.low⌉₊) := a2
      _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_right a3
  omega

theorem Count.later (h : Count e c x s v k) (t : v ≤ u) : Count e c x s u k := by
  rcases h with h|⟨w,a,b,q⟩
  · exact .inl h
  · exact .inr ⟨w,a,by omega,q⟩

section
variable (E : Eve e c d β p n N)
include E

theorem Eve.finish (h : v ≤ N) : (v:Time) ≤ byFinish (installed g).plan e.j.n := (Nat.cast_le.mpr h).trans E.fine
theorem Eve.safe (X : spot e x) : place e c x := homeSafe E.home X

/-- What becomes of the record of a cell in one date. -/
theorem Eve.step (X : spot e x) (cap : v+1 ≤ N) (live : (at' e c x v).kind ≠ .vac) :
    ¬Wr e c x v ∧ at' e c x (v+1:ℕ) = at' e c x v ∨ Wr e c x v ∧ ∃ m ≤ v, v+1 ≤ m+hi e.j ∧
      (∀ w, m ≤ w → w ≤ v → at' e c x w = at' e c x v) ∧ Follows (atCol e.j c (center e.j.s + x) m) (at' e c x (v+1:ℕ)) := by
  by_cases h : Wr e c x v
  · right
    obtain ⟨m,mv,near',same,act⟩ := call e.waiting.1 (E.safe X) (E.finish cap) live h
    exact ⟨h,m,mv,near',fun w a b => congrArg (fun z => (e.j.cell z).2) (same w a b),act⟩
  · exact .inl ⟨h,congrArg (fun z => (e.j.cell z).2) (not_not.mp h)⟩

theorem Eve.gap (X : spot e x) (cap : v+1 ≤ N) (uv : u < v) (live : (at' e c x (u+1:ℕ)).kind ≠ .vac) (a : Wr e c x u) (b : Wr e c x v) :
    u+⌈e.j.s.low⌉₊ ≤ v := by
  have := dwell e.waiting.1 (E.safe X) (E.finish cap) uv live a b
  have low : e.j.s.low ≤ ((v-u:ℕ):Time) := by
    have eq : (v:Time) = (u:Time)+((v-u:ℕ):Time) := by exact_mod_cast (Nat.add_sub_cancel' uv.le).symm
    rw [eq] at this
    exact le_of_add_le_add_left this
  have : ⌈e.j.s.low⌉₊ ≤ v-u := Nat.ceil_le.mpr low
  omega

/-- A record without a new writing lasts less than one upper dwell. -/
theorem Eve.idle (X : spot e x) (cap : v ≤ N) (live : ∀ w, a ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac)
    (none : ∀ w, a ≤ w → w < v → ¬Wr e c x w) : v < a+hi e.j := by
  by_contra! late
  obtain ⟨w,a,b,h⟩ := busy e.waiting.1 (E.safe X) (E.finish (late.trans cap)) fun w h k => live w h (k.trans late)
  exact none w a (by omega) h

theorem Eve.count (X : spot e x) (cap : v+1 ≤ N) (sv : s ≤ v) (live : ∀ w, s ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac)
    (h : Count e c x s v k) (on : Wr e c x v) : Count e c x s (v+1) (k+1) := by
  rcases h with rfl|⟨w,a,b,q,z⟩
  · exact .inr ⟨v,sv,by omega,on,by omega⟩
  have := E.gap X cap b (live _ (by omega) (by omega)) q on
  refine .inr ⟨v,sv,by omega,on,?_⟩
  rcases k with _|k
  · omega
  · simp only [Nat.add_sub_cancel] at z ⊢
    rw [Nat.add_mul]; omega

/-- The last call of a cell which has been present for two upper dwells. -/
theorem Eve.recent (X : spot e x) (cap : v ≤ N) (av : a+2*hi e.j ≤ v) (live : ∀ w, a ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac) :
    ∃ m, a ≤ m ∧ m < v ∧ Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v) := by
  have pos := hiPos e
  have some : ∃ i, i < v ∧ Wr e c x (v-1-i) ∧ a+hi e.j ≤ v-1-i := by
    by_contra! no
    have := E.idle (a:=a+hi e.j) X cap (fun w q z => live w (by omega) z) fun w q z h => by
      have := no (v-1-w) (by omega) (by rwa [show v-1-(v-1-w) = w by omega])
      omega
    omega
  obtain ⟨i,⟨i1,i2,i3⟩,least⟩ : ∃ i, (i < v ∧ Wr e c x (v-1-i) ∧ a+hi e.j ≤ v-1-i) ∧ ∀ q < i, ¬(q < v ∧ Wr e c x (v-1-q) ∧ a+hi e.j ≤ v-1-q) :=
    ⟨Nat.find some,Nat.find_spec some,fun _ => Nat.find_min some⟩
  obtain ⟨w,hw⟩ : ∃ w, w = v-1-i := ⟨_,rfl⟩
  rw [←hw] at i2 i3
  have same : ∀ u, w+1 ≤ u → u ≤ v → at' e c x u = at' e c x (w+1:ℕ) := by
    intro u lo
    induction u,lo using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ u lo ih =>
      intro le
      refine Eq.trans ?_ (ih (by omega))
      rcases E.step X (v:=u) (by omega) (live u (by omega) (by omega)) with ⟨_,q⟩|⟨q,_⟩
      · exact q
      · exact absurd ⟨by omega,by rwa [show v-1-(v-1-u) = u by omega],by omega⟩ (least (v-1-u) (by omega))
  rcases E.step X (v:=w) (by omega) (live w (by omega) (by omega)) with ⟨q,_⟩|⟨_,m,mv,near',_,act⟩
  · exact absurd i2 q
  · refine ⟨m,by omega,by omega,?_⟩
    rw [same v (by omega) le_rfl]; exact act
end

/-- The cell x has been a member since b. -/
structure Born (e : Round g) (c : ℤ) (n : ℕ) (x : ℤ) (b v : ℕ) : Prop where
  from₀ : n ≤ b
  upto : b ≤ v
  old : ∀ u, n ≤ u → u < b → (at' e c x u).kind = .germ
  now : ∀ u, b ≤ u → u ≤ v → (at' e c x u).kind = .member

/-- The cell x is still a germ. -/
def Grow (e : Round g) (c : ℤ) (n : ℕ) (x : ℤ) (v : ℕ) : Prop := ∀ u, n ≤ u → u ≤ v → (at' e c x u).kind = .germ

theorem Born.one (A : Born e c n x a v) (B : Born e c n x b u) (_h : v ≤ u) : a = b := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · rcases Nat.lt_or_ge v b with q|q
    · exact Kind.noConfusion ((B.old v (A.from₀.trans A.upto) q).symm.trans (A.now v A.upto le_rfl))
    · exact Kind.noConfusion ((B.old a A.from₀ l).symm.trans (A.now a le_rfl A.upto))
  · exact Kind.noConfusion ((A.old b B.from₀ l).symm.trans (B.now b le_rfl B.upto))

/-- The dates of a germ of the colony since s, when the next cell toward the center became a member. -/
structure Turn (e : Round g) (c : ℤ) (d : Bool) (β : Option Bool) (x : ℤ) (s v : ℕ) : Prop where
  good : Good e c d β x v
  from₀ : s ≤ v
  timer : ∃ k, 255 ≤ Fourteen.left (at' e c x v).death + k ∧ Count e c x s v k
  phase : x ≠ 0 ∧ (at' e c x v).core.val.age.val = e.j.s.U-2 ∧ (at' e c x v).marchWait.val = 2 ∧ (∀ w, s+hi e.j ≤ w → w < v → ¬Wr e c x w) ∨
    (at' e c x v).core.val.age.val = e.j.s.U-2 ∧ (at' e c x v).marchWait.val = 1 ∧
      (∃ s₁, s ≤ s₁ ∧ s₁ ≤ s+2*hi e.j ∧ ∀ w, s₁ ≤ w → w < v → ¬Wr e c x w) ∨
    (at' e c x v).core.val.age.val = e.j.s.U-1 ∧ ∃ s₂, s ≤ s₂ ∧ s₂ ≤ v ∧ s₂ ≤ s+3*hi e.j ∧
      (∀ u, s₂ ≤ u → u ≤ v → Good e c d β x u ∧ (at' e c x u).core.val.age.val = e.j.s.U-1) ∧ ∀ w, s₂+3*hi e.j ≤ w → w < v → ¬Wr e c x w

/-- A cell of the new colony. -/
structure Done (e : Round g) (c : ℤ) (d : Bool) (n : ℕ) (x : ℤ) (b v : ℕ) : Prop where
  born : Born e c n x b v
  body : Body e c d x v
  wait : 1 ≤ (at' e c x v).marchWait.val
  clock : ∃ k, 131*(at' e c x v).core.val.age.val + 132 ≤ (at' e c x v).marchWait.val + k ∧ Count e c x b v k
  timer : ∃ k, 240 ≤ Fourteen.left (at' e c x v).death + k ∧ (k = 0 ∨ ∃ w, w < v ∧ Wr e c x w ∧ b+(k-1)*⌈e.j.s.low⌉₊ ≤ w ∧ b ≤ w ∧ w ≤ b+9*hi e.j)
  early : b ≤ n+7*(x.natAbs+1)*hi e.j
  order : x ≠ 0 → ∃ s, Born e c n (Row.inr x) s v ∧ s ≤ b ∧ b ≤ s+7*hi e.j

/-- Between x and the center some cell of the colony is still a germ. -/
def Held (e : Round g) (c x : ℤ) (v : ℕ) : Prop :=
  ∃ w, within e w ∧ w.natAbs < x.natAbs ∧ (w = 0 ∨ w.sign = x.sign) ∧ (at' e c w v).kind = .germ

/-- The state of the home at the date v. -/
structure Tide (e : Round g) (c : ℤ) (d : Bool) (β : Option Bool) (n v : ℕ) : Prop where
  held : ∀ x, spot e x → Held e c x v → Rest e c d β x v
  cell : ∀ x, within e x → (∃ b, Done e c d n x b v) ∨ Grow e c n x v ∧
    (x = 0 ∧ Turn e c d β x n v ∨ x ≠ 0 ∧ ((at' e c (Row.inr x) v).kind = .germ ∨ ∃ s, Born e c n (Row.inr x) s v ∧ Turn e c d β x s v))
  joint : ∀ x r, within e x → within e (x+sign r) → (at' e c x v).kind = .member → (at' e c (x+sign r) v).kind = .member →
    siblings (at' e c x v).core.val (at' e c (x+sign r) v).core.val r

theorem within.inr (I : within e x) (z : x ≠ 0) : within e (Row.inr x) := by
  have q := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  unfold within at I ⊢; unfold Row.inr
  rcases lt_or_gt_of_ne z with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

theorem within.small (I : within e x) : x.natAbs+1 ≤ e.j.s.Q+1 := by
  have q := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  unfold within at I; omega

theorem Held.inner (I : within e x) (z : x ≠ 0) (h : (at' e c (Row.inr x) v).kind = .germ) : Held e c x v := by
  refine ⟨Row.inr x,I.inr z,by have := Row.inr_abs z; omega,?_,h⟩
  unfold Row.inr
  rcases lt_or_gt_of_ne z with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]
    rcases (by omega : x = -1 ∨ x < -1) with q|q
    · left; omega
    · right; exact Int.sign_eq_neg_one_of_neg (by omega)
  · rw [Int.sign_eq_one_of_pos h]
    rcases (by omega : x = 1 ∨ 1 < x) with q|q
    · left; omega
    · right; exact Int.sign_eq_one_of_pos (by omega)

/-- The neighbors of a held cell are held, or a germ of the colony. -/
theorem Held.beside (h : Held e c x v) (r : Bool) : Held e c (x+sign r) v ∨ within e (x+sign r) ∧ (at' e c (x+sign r) v).kind = .germ := by
  obtain ⟨w,I,l,s,k⟩ := h
  rcases sideways x r with ⟨z,eq,a⟩|⟨z,_,a⟩
  · by_cases same : w = x+sign r
    · right; rw [←same]; exact ⟨I,k⟩
    left
    refine ⟨w,I,?_,?_,k⟩
    · by_contra no
      have ab : w.natAbs = (x+sign r).natAbs := by omega
      apply same
      rw [eq] at ab ⊢
      unfold Row.inr at ab ⊢
      rcases s with rfl|s
      · rcases lt_or_gt_of_ne z with h|h
        · rw [Int.sign_eq_neg_one_of_neg h] at ab ⊢; omega
        · rw [Int.sign_eq_one_of_pos h] at ab ⊢; omega
      · rcases lt_or_gt_of_ne z with h|h
        · rw [Int.sign_eq_neg_one_of_neg h] at ab s ⊢
          have := Int.sign_eq_neg_one_iff_neg.mp s; omega
        · rw [Int.sign_eq_one_of_pos h] at ab s ⊢
          have := Int.sign_eq_one_iff_pos.mp s; omega
    · rcases s with rfl|s
      · exact .inl rfl
      by_cases o : w = 0
      · exact .inl o
      right
      rw [s,eq]
      unfold Row.inr
      rcases lt_or_gt_of_ne z with h|h
      · rw [Int.sign_eq_neg_one_of_neg h] at s ⊢
        have := Int.sign_eq_neg_one_iff_neg.mp s
        exact (Int.sign_eq_neg_one_of_neg (by omega)).symm
      · rw [Int.sign_eq_one_of_pos h] at s ⊢
        have := Int.sign_eq_one_iff_pos.mp s
        exact (Int.sign_eq_one_of_pos (by omega)).symm
  · left
    refine ⟨w,I,by omega,?_,k⟩
    rcases s with rfl|s
    · exact .inl rfl
    by_cases o : x = 0
    · subst o; simp at l
    right
    rw [s]
    rcases lt_or_gt_of_ne o with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]
      refine (Int.sign_eq_neg_one_of_neg ?_).symm
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at a ⊢ <;> omega
    · rw [Int.sign_eq_one_of_pos h]
      refine (Int.sign_eq_one_of_pos ?_).symm
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at a ⊢ <;> omega
#print axioms Held.beside

section
variable (E : Eve e c d β p n N) (H : Tide e c d β n v)
include E H

omit E H in
theorem Tide.grow (_E : Eve e c d β p n N) (H : Tide e c d β n v) (I : within e x) (h : (at' e c x v).kind = .germ) : Grow e c n x v ∧
    (x = 0 ∧ Turn e c d β x n v ∨ x ≠ 0 ∧ ((at' e c (Row.inr x) v).kind = .germ ∨ ∃ s, Born e c n (Row.inr x) s v ∧ Turn e c d β x s v)) :=
  (H.cell x I).resolve_left fun ⟨_,D⟩ => Kind.noConfusion (h.symm.trans D.body.member)

omit E H in
theorem Tide.done (_E : Eve e c d β p n N) (H : Tide e c d β n v) (I : within e x) (nv : n ≤ v) (h : (at' e c x v).kind = .member) : ∃ b, Done e c d n x b v :=
  (H.cell x I).resolve_right fun q => Kind.noConfusion ((q.1 v nv le_rfl).symm.trans h)

omit E H in
theorem Tide.either (_E : Eve e c d β p n N) (H : Tide e c d β n v) (I : within e x) (nv : n ≤ v) : (at' e c x v).kind = .germ ∨ (at' e c x v).kind = .member :=
  (H.cell x I).elim (fun ⟨_,D⟩ => .inr D.body.member) fun q => .inl (q.1 v nv le_rfl)

/-- A germ of the colony shows one of the two last ages. -/
theorem Tide.state (I : within e x) (h : (at' e c x v).kind = .germ) : Good e c d β x v ∧
    ((at' e c x v).core.val.age.val = e.j.s.U-2 ∨ (at' e c x v).core.val.age.val = e.j.s.U-1) := by
  have of : ∀ {s}, Turn e c d β x s v → Good e c d β x v ∧
      ((at' e c x v).core.val.age.val = e.j.s.U-2 ∨ (at' e c x v).core.val.age.val = e.j.s.U-1) := fun T =>
    ⟨T.good,T.phase.elim (fun q => .inl q.2.1) fun q => q.elim (fun q => .inl q.1) fun q => .inr q.1⟩
  rcases (H.grow E I h).2 with ⟨_,T⟩|⟨z,k|⟨s,_,T⟩⟩
  · exact of T
  · have R := H.held x I.spot (Held.inner I z k)
    exact ⟨R.good,.inl R.age⟩
  · exact of T

omit E H in
theorem Turn.soon (E : Eve e c d β p n N) (_H : Tide e c d β n v) {s : ℕ} (I : within e x) (cap : v ≤ N) (ns : n ≤ s) (G : Grow e c n x v) (T : Turn e c d β x s v) : v < s+7*hi e.j := by
  have pos := hiPos e
  have live : ∀ w, s ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac := fun w a b => by rw [G w (by omega) b]; decide
  rcases T.phase with ⟨_,_,_,q⟩|⟨_,_,s₁,a,b,q⟩|⟨_,s₂,a,_,b,_,q⟩
  · have := E.idle I.spot cap (fun w q => live w (by omega)) q; omega
  · have := E.idle I.spot cap (fun w q => live w (by omega)) q; omega
  · have := E.idle I.spot cap (fun w q => live w (by omega)) q; omega

theorem Tide.soon (cap : v ≤ N) (nv : n ≤ v) (I : within e x) (h : (at' e c x v).kind = .germ) : v < n+7*(x.natAbs+1)*hi e.j := by
  suffices ∀ k x, x.natAbs = k → within e x → (at' e c x v).kind = .germ → v < n+7*(k+1)*hi e.j from this _ x rfl I h
  intro k
  induction k with
  | zero =>
    intro x h I on
    obtain rfl : x = 0 := by omega
    obtain ⟨G,q⟩ := H.grow E I on
    rcases q with ⟨_,T⟩|⟨z,_⟩
    · have := T.soon E H I cap le_rfl G; omega
    · exact absurd rfl z
  | succ k ih =>
    intro x h I on
    have z : x ≠ 0 := by rintro rfl; simp at h
    have i := Row.inr_abs z
    have eq : 7*(k+1+1)*hi e.j = 7*(k+1)*hi e.j + 7*hi e.j := by ring
    obtain ⟨G,q⟩ := H.grow E I on
    rcases q with ⟨o,_⟩|⟨_,k'|⟨s,B,T⟩⟩
    · exact absurd o z
    · have := ih _ (by omega) (I.inr z) k'; omega
    · obtain ⟨b,D⟩ := H.done E (I.inr z) nv (B.now v B.upto le_rfl)
      have s1 := B.one D.born le_rfl
      have := D.early
      have := T.soon E H I cap B.from₀ G
      rw [show (Row.inr x).natAbs = k by omega] at *
      omega

theorem Tide.dusk (cap : v ≤ N) (nv : n ≤ v) (I : within e x) (h : (at' e c x v).kind = .germ) : (v:Time) ≤ Ripe.dusk e := by
  refine (Nat.cast_le.mpr ?_).trans E.dusk
  have a := H.soon E cap nv I h
  have b : 7*(x.natAbs+1)*hi e.j ≤ 7*(e.j.s.Q+1)*hi e.j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ I.small)
  omega

omit E H in
/-- The age of a member is small all the time, and 0 in its first ten dwells. -/
theorem Done.low (E : Eve e c d β p n N) (_H : Tide e c d β n v) (cap : v ≤ N) (D : Done e c d n x b v) : 4*(at' e c x v).core.val.age.val ≤ 3*e.j.s.Q ∧
    (v ≤ b+10*hi e.j → (at' e c x v).core.val.age.val = 0) := by
  obtain ⟨k,a,q⟩ := D.clock
  have w : (at' e c x v).marchWait.val ≤ 132 := by have := (at' e c x v).marchWait.isLt; have : p₁ = 132 := rfl; omega
  have S := E.span
  have W := E.wide
  have nb := D.born.from₀
  constructor
  · have := q.le (j:=7*(e.j.s.Q+1)+900000000002) (by omega)
    omega
  · intro h
    have := q.le h
    omega

theorem Done.young (cap : v ≤ N) (D : Done e c d n x b v) : (at' e c x v).core.val.age.val < e.j.s.U-1 := by
  have := (D.low E H cap).1
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
  have := E.wide
  omega

omit E H in
theorem Done.rest (_E : Eve e c d β p n N) (_H : Tide e c d β n v) (D : Done e c d n x b v) : 200 ≤ Fourteen.left (at' e c x v).death := by
  obtain ⟨k,a,q⟩ := D.timer
  rcases q with q|⟨w,h1,h2,h3,h4,h5⟩
  · omega
  have : Count e c x b (w+1) k := .inr ⟨w,h4,by omega,h2,h3⟩
  have := this.le (j:=10) (by have := hiPos e; omega)
  omega

theorem Turn.rest {s : ℕ} (I : within e x) (cap : v ≤ N) (ns : n ≤ s) (G : Grow e c n x v) (T : Turn e c d β x s v) :
    241 ≤ Fourteen.left (at' e c x v).death := by
  obtain ⟨k,a,q⟩ := T.timer
  have := q.le (T.soon E H I cap ns G).le
  omega
end
#print axioms Tide.dusk
#print axioms Done.low

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
