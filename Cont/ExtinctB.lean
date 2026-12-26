module

public import Cont.ExtinctA

/-! The induction over ages and pitches for the arm cells of one strip, on a record of the strip by dates. Pitch 0 is the
end of the root row, pitches 1..Q carry the arm. Dates are counted in the window, H is the upper dwell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
noncomputable section

/-- The date, in upper dwells, from which the arm cells at distance m are A ages above the base. One age costs 132
dwells, one pitch 66. The term with 670 pays, once for each pitch, for a neighbour at the last age which holds a cell
of age zero. -/
def due (Q A m : ℕ) : ℕ := 132*A+66*m+670*min (A+m-1) Q+2

theorem due_two (Q A m : ℕ) : 2 ≤ due Q A m := by unfold due; omega

theorem due_out (Q A m : ℕ) : due Q (A+1) m = due Q A (m+1)+66 := by
  unfold due
  rw [show A+1+m-1 = A+(m+1)-1 by omega]
  omega

theorem due_far (Q A m : ℕ) : due Q A m+66 ≤ due Q A (m+1) := by
  unfold due
  have : min (A+m-1) Q ≤ min (A+(m+1)-1) Q := min_le_min (by omega) le_rfl
  omega

theorem due_mono (Q A : ℕ) {m k : ℕ} (h : m ≤ k) : due Q A m ≤ due Q A k := by
  unfold due
  have : min (A+m-1) Q ≤ min (A+k-1) Q := min_le_min (by omega) le_rfl
  omega

theorem due_first (Q : ℕ) {m : ℕ} (m1 : 1 ≤ m) (mQ : m ≤ Q) : due Q 0 m+802 ≤ due Q 1 m := by
  unfold due
  rw [show 0+m-1 = m-1 by omega,show 1+m-1 = m by omega,min_eq_left mQ,min_eq_left (by omega : m-1 ≤ Q)]
  omega

/-- **The counter of one cell by dates**, from p to n, while the cell keeps its age. `c i` is the number of calls left at date i,
`free u`: nothing holds the cell at date u. Each stretch of H dates has a commit; its read is less than H dates before it. A commit
lowers the counter by one while it is above 65, and at any value if its read is free. -/
structure Ticks (H p n : ℕ) (c : ℕ → ℕ) (free : ℕ → Prop) : Prop where
  call : ∀ i, p+H ≤ i → i ≤ n → ∃ u w, u < w ∧ p < w ∧ w ≤ i ∧ i < w+H ∧ w ≤ u+H ∧
    c i ≤ max (c (w-1)-1) 65 ∧ (free u → c i < c (w-1))
  keep : ∀ b, p ≤ b → b ≤ n → c b ≤ max (c p) 65

namespace Ticks
variable {H p n : ℕ} {c : ℕ → ℕ} {free : ℕ → Prop}

/-- K commits in K·H dates: the counter is K lower, or in its last half. -/
theorem settle (T : Ticks H p n c free) :
    ∀ K i, p+K*H ≤ i → i ≤ n → c i ≤ max (c p-K) 65 := by
  intro K
  induction K with
  | zero => intro i pi iN; have := T.keep i (by omega) iN; omega
  | succ K ih =>
    intro i pi iN
    rw [Nat.succ_mul] at pi
    obtain ⟨u,w,uw,pw,wi,iw,_,le,_⟩ := T.call i (by omega) iN
    have := ih (w-1) (by omega) (by omega)
    omega

/-- **From 66 on, with free reads, each commit counts**: K·H dates after p the counter is at most 66-K. -/
theorem drain (T : Ticks H p n c free) (start : c p ≤ 66) (all : ∀ u, p < u → u ≤ n → free u) :
    ∀ K i, p+K*H ≤ i → i ≤ n → c i+K ≤ 66 := by
  intro K
  induction K with
  | zero => intro i pi iN; have := T.keep i (by omega) iN; omega
  | succ K ih =>
    intro i pi iN
    rw [Nat.succ_mul] at pi
    obtain ⟨u,w,uw,pw,wi,iw,wu,le,fr⟩ := T.call i (by omega) iN
    have h := ih (w-1) (by omega) (by omega)
    rcases K with _|K
    · omega
    · rw [Nat.succ_mul] at pi
      have := fr (all u (by omega) (by omega))
      omega

/-- **The sharp stall.** A cell with at most 66 calls left which keeps its age for 66·H dates is held at some date after p. -/
theorem fire (T : Ticks H p n c free) (start : c p ≤ 66) (long : p+66*H ≤ n) (pos : 1 ≤ c n) :
    ∃ u, p < u ∧ u ≤ n ∧ ¬free u := by
  by_contra no
  push Not at no
  have := T.drain start no 66 n long le_rfl
  omega

end Ticks

/-- The counter of a cell which begins at the date p: every read is at p or later. -/
structure Sparks (H p n : ℕ) (c : ℕ → ℕ) (free : ℕ → Prop) : Prop where
  call : ∀ i, p+H ≤ i → i ≤ n → ∃ u w, p ≤ u ∧ u < w ∧ w ≤ i ∧ i < w+H ∧ (free u → c i < c (w-1))
  keep : ∀ b, p ≤ b → b ≤ n → c b ≤ max (c p) 65

/-- A new cell starts with 65 calls left; held at no date, it is one age up after 65·H dates. -/
theorem Sparks.fire {H p n : ℕ} {c : ℕ → ℕ} {free : ℕ → Prop} (T : Sparks H p n c free) (start : c p ≤ 65) (long : p+65*H ≤ n)
    (pos : 1 ≤ c n) : ∃ u, p ≤ u ∧ u ≤ n ∧ ¬free u := by
  by_contra no
  push Not at no
  have key : ∀ K i, p+K*H ≤ i → i ≤ n → c i+K ≤ 65 := by
    intro K
    induction K with
    | zero => intro i pi iN; have := T.keep i (by omega) iN; omega
    | succ K ih =>
      intro i pi iN
      rw [Nat.succ_mul] at pi
      obtain ⟨u,w,pu,uw,wi,iw,fr⟩ := T.call i (by omega) iN
      have h := ih (w-1) (by omega) (by omega)
      have := fr (no u pu (by omega))
      omega
  have := key 65 n long le_rfl
  omega

/-- The record of a strip. `on m n`: an arm cell of the strip stands at pitch m at date n. `root n`: the end member of
the root row stands at pitch 0. `old m n`: a cell of another kind at the last age stands at pitch m. `loose m n`: the read
at date n lets the call of the cell at pitch m count. `gate`: the agreement of the cells at the age U-2: a cell counts down when the outer
one lets it pass and the inner one is gone or at the last age; beside an inner one which is at U-2 as well it comes to rest (`set`). `ticks`, `sparks`: the counter `owe` of a standing cell and of a new cell, by dates. -/
structure Climb (H Q U N : ℕ) (on : ℕ → ℕ → Prop) (age owe : ℕ → ℕ → ℕ) (root : ℕ → Prop) (old loose : ℕ → ℕ → Prop) :
    Prop where
  zero : ∀ n, ¬on 0 n
  edge : ∀ n, ¬on (Q+1) n
  mono : ∀ m a b, a ≤ b → b ≤ N → (∀ i, a ≤ i → i ≤ b → on m i) → age m a ≤ age m b
  born : ∀ m n, 1 ≤ m → H ≤ n+1 → n+1 ≤ N → ¬on m n → on m (n+1) →
    owe m (n+1) ≤ 65 ∧ ∃ i, i ≤ n ∧ n+1 ≤ i+H ∧ (on (m-1) i ∨ (m = 1 ∧ root i)) ∧ age (m-1) i = age m (n+1)
  fresh : ∀ m n, 2*H ≤ n → n ≤ N → on m n → owe m n ≤ 132
  keep : ∀ m a b, a ≤ b → b ≤ N → (∀ i, a ≤ i → i ≤ b → on m i) → age m b = age m a → owe m b ≤ max (owe m a) 65
  ticks : ∀ m a b, H ≤ a → b ≤ N → (∀ i, a ≤ i → i ≤ b → on m i) → age m b = age m a → age m b+1 < U →
    Ticks H a b (owe m) (loose m)
  sparks : ∀ m a b, ¬on m a → a+1 ≤ b → b ≤ N → (∀ i, a+1 ≤ i → i ≤ b → on m i) → age m b = age m (a+1) → age m b+1 < U →
    Sparks H (a+1) b (owe m) (loose m)
  owes : ∀ m n, 1 ≤ owe m n
  free : ∀ m i, 1 ≤ m → m ≤ Q → i ≤ N → on m i → age m i+2 < U → (age m i = 0 → ¬old (m-1) i ∧ ¬old (m+1) i) →
    (on (m+1) i → age m i ≤ age (m+1) i) → (on (m-1) i → age m i+1 ≤ age (m-1) i) →
    (m = 1 → root i → age m i+1 ≤ age 0 i) → loose m i
  short : ∀ p a b, old p a → a+267*H ≤ b → b ≤ a+1000*H → b ≤ N → ¬old p b
  burnt : ∀ m a b, a+267*H ≤ b → b ≤ N → (∀ i, a ≤ i → i ≤ b → on m i) → age m a+1 ≠ U
  cap : ∀ m n, on m n → age m n+1 ≤ U
  young : ∀ m n, n+1 ≤ N → ¬on m n → on m (n+1) → age m (n+1)+2 < U
  gate : ∃ set : ℕ → ℕ → Prop,
    (∀ m i, 1 ≤ m → m ≤ Q → 2*H ≤ i → i ≤ N → on m i → age m i+2 = U → (on (m+1) i → U ≤ age (m+1) i+1 ∨ (age (m+1) i+2 = U ∧ set (m+1) i) ∨ age (m+1) i+3 < U) →
      (on (m-1) i → U ≤ age (m-1) i+1 ∨ age (m-1) i+3 < U) → (m = 1 → root i → U ≤ age 0 i+1 ∨ age 0 i+3 < U) → loose m i) ∧
    (∀ m b c, 1 ≤ m → m ≤ Q → 2*H ≤ b → b+132*H ≤ c → c ≤ N →
      (∀ i, b ≤ i → i ≤ c → (on m i ∧ age m i+2 = U) ∧ (on (m-1) i ∧ age (m-1) i+2 = U) ∧
        (on (m+1) i → U ≤ age (m+1) i+1 ∨ (age (m+1) i+2 = U ∧ set (m+1) i) ∨ age (m+1) i+3 < U)) → set m c)

/-- The first date of a run. -/
theorem run_start {P : ℕ → Prop} {n : ℕ} (h : P n) :
    ∃ f, f ≤ n ∧ (∀ i, f ≤ i → i ≤ n → P i) ∧ (f = 0 ∨ ¬P (f-1)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i _ y => by rwa [show i = 0 by omega],.inl rfl⟩
  | succ n ih =>
    by_cases b : P n
    · obtain ⟨f,fn,all,st⟩ := ih b
      refine ⟨f,by omega,fun i x y => ?_,st⟩
      rcases Nat.lt_or_ge n i with r|r
      · rwa [show i = n+1 by omega]
      · exact all i x r
    · exact ⟨n+1,le_rfl,fun i x y => by rwa [show i = n+1 by omega],.inr (by rw [Nat.add_sub_cancel]; exact b)⟩

namespace Climb
variable {H Q U N : ℕ} {on : ℕ → ℕ → Prop} {age owe : ℕ → ℕ → ℕ} {root : ℕ → Prop} {old loose : ℕ → ℕ → Prop}
variable (C : Climb H Q U N on age owe root old loose)
include C

/-- A cell which is still at the base age of its level stands there from T on, with at most 66 calls left. -/
theorem primed {m A B T n : ℕ} (m1 : 1 ≤ m) (nN : n ≤ N) (BU : B+1 < U)
    (own : ∀ i, due Q A m*H ≤ i → i ≤ N → on m i → B ≤ age m i)
    (inn : ∀ i, due Q (A+1) (m-1)*H ≤ i → i ≤ N → (on (m-1) i ∨ (m = 1 ∧ root i)) → B+1 ≤ age (m-1) i)
    (t0 : due Q A m*H+66*H ≤ T) (t1 : due Q (A+1) (m-1)*H+H ≤ T) (Tn : T ≤ n) (here : on m n) (low : age m n ≤ B) :
    ∀ i, T ≤ i → i ≤ n → on m i ∧ age m i = B ∧ owe m i ≤ 66 := by
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => on m i) here
  have twoH : 2*H ≤ due Q A m*H := Nat.mul_le_mul_right H (due_two Q A m)
  by_cases early : f ≤ due Q A m*H
  · have on0 := all _ early (by omega)
    have a0 := own _ le_rfl (by omega) on0
    intro i Ti iN
    have oni := all i (by omega) iN
    have x1 := C.mono m (due Q A m*H) i (by omega) (by omega) (fun q x y => all q (by omega) (by omega))
    have x2 := C.mono m i n iN nN (fun q x y => all q (by omega) y)
    have T1 := C.ticks m (due Q A m*H) i (by omega) (by omega) (fun q x y => all q (by omega) (by omega)) (by omega) (by omega)
    have := T1.settle 66 i (by omega) le_rfl
    have := C.fresh m _ twoH (by omega) on0
    exact ⟨oni,by omega,by omega⟩
  · have f1 : 1 ≤ f := by omega
    have off : ¬on m (f-1) := st.resolve_left (by omega)
    have onf := all f le_rfl fn
    obtain ⟨small,i0,i0f,fi0,wr,same⟩ := C.born m (f-1) m1 (by omega) (by omega) off (by rwa [Nat.sub_add_cancel f1])
    rw [Nat.sub_add_cancel f1] at small fi0 same
    have af := own f (by omega) (by omega) onf
    have up := C.mono m f n fn nN (fun i x y => all i x y)
    have before : i0 < due Q (A+1) (m-1)*H := by
      by_contra h
      have := inn i0 (by omega) (by omega) wr
      omega
    intro i Ti iN
    have oni := all i (by omega) iN
    have x1 := C.mono m f i (by omega) (by omega) (fun q x y => all q x (by omega))
    have x2 := C.mono m i n iN nN (fun q x y => all q (by omega) y)
    have k := C.keep m f i (by omega) (by omega) (fun q x y => all q x (by omega)) (by omega)
    exact ⟨oni,by omega,by omega⟩

/-- **The sharp stall of an arm cell.** A cell which is at the age B or below at the date n, where B is its age from q on, 132 dwells
before n, and its inner neighbour is ahead from p on, 66 dwells before n: some neighbour holds it at a date after p. A cell which
begins after p has 65 calls left and reads nothing older than itself. -/
theorem stalled {m B q p n : ℕ} (m1 : 1 ≤ m) (nN : n ≤ N) (BU : B+1 < U) (q2 : 2*H ≤ q) (qp : q+66*H ≤ p) (pn : p+66*H ≤ n)
    (own : ∀ i, q ≤ i → i ≤ N → on m i → B ≤ age m i)
    (inn : ∀ i, p ≤ i → i ≤ N → (on (m-1) i ∨ (m = 1 ∧ root i)) → B+1 ≤ age (m-1) i)
    (here : on m n) (low : age m n ≤ B) : ∃ i, p < i ∧ i ≤ n ∧ on m i ∧ age m i = B ∧ ¬loose m i := by
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => on m i) here
  have ages : ∀ i, q ≤ i → f ≤ i → i ≤ n → age m i = B := fun i qi fi iN => by
    have := own i qi (by omega) (all i fi iN)
    have := C.mono m i n iN nN (fun q x y => all q (by omega) y)
    omega
  by_cases late : p < f
  · have f1 : 1 ≤ f := by omega
    have off : ¬on m (f-1) := st.resolve_left (by omega)
    have onf := all f le_rfl fn
    obtain ⟨small,i0,i0f,fi0,wr,same⟩ := C.born m (f-1) m1 (by omega) (by omega) off (by rwa [Nat.sub_add_cancel f1])
    rw [Nat.sub_add_cancel f1] at small fi0 same
    have af := ages f (by omega) le_rfl fn
    have before : i0 < p := by
      by_contra h
      have := inn i0 (by omega) (by omega) wr
      omega
    have S := C.sparks m (f-1) n off (by omega) nN (fun i x y => all i (by omega) y)
      (by rw [Nat.sub_add_cancel f1]; have := ages n (by omega) fn le_rfl; omega) (by have := ages n (by omega) fn le_rfl; omega)
    rw [Nat.sub_add_cancel f1] at S
    obtain ⟨i,fi,iN,nl⟩ := S.fire small (by omega) (C.owes m n)
    exact ⟨i,by omega,iN,all i fi iN,ages i (by omega) fi iN,nl⟩
  · have an := ages n (by omega) fn le_rfl
    have ap := ages p (by omega) (by omega) (by omega)
    have start : owe m p ≤ 66 := by
      by_cases early : f ≤ q
      · have aq := ages q le_rfl early (by omega)
        have T1 := C.ticks m q p (by omega) (by omega) (fun i x y => all i (by omega) (by omega)) (by omega) (by omega)
        have := T1.settle 66 p (by omega) le_rfl
        have := C.fresh m q q2 (by omega) (all q early (by omega))
        omega
      · have f1 : 1 ≤ f := by omega
        have off : ¬on m (f-1) := st.resolve_left (by omega)
        have small := (C.born m (f-1) m1 (by omega) (by omega) off (by rw [Nat.sub_add_cancel f1]; exact all f le_rfl fn)).1
        rw [Nat.sub_add_cancel f1] at small
        have af := ages f (by omega) le_rfl fn
        have k := C.keep m f p (by omega) (by omega) (fun i x y => all i x (by omega)) (by omega)
        omega
    have T2 := C.ticks m p n (by omega) nN (fun i x y => all i (by omega) y) (by omega) (by omega)
    obtain ⟨i,pi,iN,nl⟩ := T2.fire start pn (C.owes m n)
    exact ⟨i,pi,iN,all i (by omega) iN,ages i (by omega) (by omega) iN,nl⟩

/-- **One level at one pitch.** -/
theorem level {m A B n : ℕ} (m1 : 1 ≤ m) (mQ : m ≤ Q) (nN : n ≤ N) (BU : B+2 < U) (first : B = 0 → A = 0)
    (own : ∀ i, due Q A m*H ≤ i → i ≤ N → on m i → B ≤ age m i)
    (inn : ∀ i, due Q (A+1) (m-1)*H ≤ i → i ≤ N → (on (m-1) i ∨ (m = 1 ∧ root i)) → B+1 ≤ age (m-1) i)
    (out : ∀ i, due Q A (m+1)*H ≤ i → i ≤ N → on (m+1) i → B ≤ age (m+1) i)
    (late : due Q (A+1) m*H ≤ n) (here : on m n) : B+1 ≤ age m n := by
  by_contra low
  have e2 : due Q (A+1) (m-1) = due Q A m+66 := by
    have := due_out Q A (m-1)
    rwa [Nat.sub_add_cancel m1] at this
  have h1 : due Q (A+1) m*H = due Q A (m+1)*H+66*H := by rw [due_out Q A m,Nat.add_mul]
  have h2 : due Q (A+1) (m-1)*H = due Q A m*H+66*H := by rw [e2,Nat.add_mul]
  have h3 : due Q A m*H+66*H ≤ due Q A (m+1)*H := by
    have := Nat.mul_le_mul_right H (due_far Q A m)
    rwa [Nat.add_mul] at this
  have twoH : 2*H ≤ due Q A m*H := Nat.mul_le_mul_right H (due_two Q A m)
  have inner (i : ℕ) (x : due Q (A+1) (m-1)*H ≤ i) (y : i ≤ N) (ai : age m i = B) :
      (on (m-1) i → age m i+1 ≤ age (m-1) i) ∧ (m = 1 → root i → age m i+1 ≤ age 0 i) := by
    refine ⟨fun h => ?_,fun h r => ?_⟩
    · have := inn i x y (.inl h)
      omega
    · have := inn i x y (.inr ⟨h,r⟩)
      rw [show m-1 = 0 by omega] at this
      omega
  by_cases b0 : B = 0
  · have A0 := first b0
    have gap : due Q A m*H+802*H ≤ due Q (A+1) m*H := by
      subst A0
      have := Nat.mul_le_mul_right H (due_first Q m1 mQ)
      rwa [Nat.add_mul] at this
    have P := C.primed (T := due Q A m*H+67*H) m1 nN (by omega) own inn (by omega) (by omega) (by omega) here (by omega)
    have ph : ∀ c, due Q A m*H+67*H ≤ c → c+66*H ≤ n → ∃ i, c ≤ i ∧ i ≤ c+66*H ∧ (old (m-1) i ∨ old (m+1) i) := by
      intro c Tc cn
      have pc := P c Tc (by omega)
      have pe := P (c+66*H) (by omega) cn
      have T := C.ticks m c (c+66*H) (by omega) (by omega) (fun q x y => (P q (by omega) (by omega)).1) (by omega) (by omega)
      obtain ⟨i,ci,ie,nl⟩ := T.fire pc.2.2 le_rfl (C.owes m _)
      refine ⟨i,ci.le,ie,?_⟩
      by_contra no
      rw [not_or] at no
      obtain ⟨oni,ai,_⟩ := P i (by omega) (by omega)
      have z := inner i (by omega) (by omega) ai
      exact nl (C.free m i m1 mQ (by omega) oni (by omega) (fun _ => no) (fun _ => by omega) z.1 z.2)
    obtain ⟨i1,a1,b1,o1⟩ := ph _ le_rfl (by omega)
    obtain ⟨i2,a2,b2,o2⟩ := ph (i1+267*H) (by omega) (by omega)
    obtain ⟨i3,a3,b3,o3⟩ := ph (i2+267*H) (by omega) (by omega)
    have s12 := fun p (h : old p i1) => C.short p i1 i2 h (by omega) (by omega) (by omega)
    have s13 := fun p (h : old p i1) => C.short p i1 i3 h (by omega) (by omega) (by omega)
    have s23 := fun p (h : old p i2) => C.short p i2 i3 h (by omega) (by omega) (by omega)
    rcases o1 with o1|o1 <;> rcases o2 with o2|o2 <;> rcases o3 with o3|o3 <;>
      first | exact s12 _ o1 o2 | exact s13 _ o1 o3 | exact s23 _ o2 o3
  · obtain ⟨i,pi,iN,oni,ai,nl⟩ := C.stalled (m := m) (B := B) (q := n-132*H) (p := n-66*H) m1 nN (by omega) (by omega) (by omega)
      (by omega) (fun i x y z => own i (by omega) y z) (fun i x y z => inn i (by omega) y z) here (by omega)
    have z := inner i (by omega) (by omega) ai
    exact nl (C.free m i m1 mQ (by omega) oni (by omega) (fun h => by omega)
      (fun h => by have := out i (by omega) (by omega) h; omega) z.1 z.2)

/-- **The ages climb.** From date `due Q A m` (in dwells) the arm cells at pitch m are A ages above the base. -/
theorem climbs {B0 : ℕ} (base : ∀ m n, n ≤ N → on m n → B0 ≤ age m n)
    (rootAge : ∀ A n, B0+A < U → due Q A 0*H ≤ n → n ≤ N → root n → B0+A ≤ age 0 n) :
    ∀ A, B0+A+1 < U → ∀ m, 1 ≤ m → m ≤ Q → ∀ n, due Q A m*H ≤ n → n ≤ N → on m n → B0+A ≤ age m n := by
  intro A
  induction A with
  | zero => intro _ m _ _ n _ nN h; exact base m n nN h
  | succ A ih =>
    intro AU m
    induction m with
    | zero => intro h; omega
    | succ k ihk =>
      intro _ kQ n late nN here
      have ihA := ih (by omega)
      have key := C.level (m := k+1) (A := A) (B := B0+A) (by omega) kQ nN (by omega) (by omega)
        (fun i x y z => ihA (k+1) (by omega) kQ i x y z) ?_ ?_ late here
      · omega
      · intro i x y z
        simp only [Nat.add_sub_cancel] at x z ⊢
        rcases z with z|⟨k1,z⟩
        · by_cases k0 : k = 0
          · subst k0
            exact (C.zero i z).elim
          · have := ihk (by omega) (by omega) i x y z
            omega
        · have k0 : k = 0 := by omega
          subst k0
          have := rootAge (A+1) i (by omega) x y z
          omega
      · intro i x y z
        by_cases e : k+1 = Q
        · rw [e] at z
          exact (C.edge i z).elim
        · exact ihA (k+1+1) (by omega) (by omega) i x y z

/-- From a date on where all ages are at least U-2, no new cell comes. -/
theorem stand {V m i n : ℕ} (ages : ∀ m n, 1 ≤ m → m ≤ Q → V ≤ n → n ≤ N → on m n → U ≤ age m n+2) (m1 : 1 ≤ m) (mQ : m ≤ Q)
    (Vi : V ≤ i) (iN : i ≤ n) (nN : n ≤ N) (here : on m n) : on m i ∧ age m i ≤ age m n := by
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => on m i) here
  have fV : f ≤ V := by
    by_contra late
    have f1 : 1 ≤ f := by omega
    have off : ¬on m (f-1) := st.resolve_left (by omega)
    have y := C.young m (f-1) (by omega) off (by rw [Nat.sub_add_cancel f1]; exact all f le_rfl fn)
    rw [Nat.sub_add_cancel f1] at y
    have := ages m f m1 mQ (by omega) (by omega) (all f le_rfl fn)
    omega
  exact ⟨all i (by omega) iN,C.mono m i n iN nN fun q x y => all q (by omega) y⟩

/-- **The agreement, from the outside in, and the step, from the inside out.** A strip whose ages are at least U-2, beside a root which
is not at U-2, is at the last age after 264 dwells for each pitch. -/
theorem turned {V : ℕ} (V2 : 2*H ≤ V) (ages : ∀ m n, 1 ≤ m → m ≤ Q → V ≤ n → n ≤ N → on m n → U ≤ age m n+2)
    (rootAge : ∀ n, V ≤ n → n ≤ N → root n → U ≤ age 0 n+1) :
    ∀ m, 1 ≤ m → m ≤ Q → ∀ n, V+Q*(132*H)+m*(132*H) ≤ n → n ≤ N → on m n → U ≤ age m n+1 := by
  obtain ⟨set,go,rest⟩ := C.gate
  have first : ∀ e m, m+e = Q+1 → 2 ≤ m → ∀ n, V+e*(132*H) ≤ n → n ≤ N → on m n → age m n+2 = U → on (m-1) n →
      age (m-1) n+2 = U → set m n := by
    intro e
    induction e with
    | zero =>
      intro m me _ n _ _ h
      obtain rfl : m = Q+1 := by omega
      exact (C.edge n h).elim
    | succ e ih =>
      intro m me m2 n late nN h1 a1 h2 a2
      rw [show (e+1)*(132*H) = e*(132*H)+132*H by ring] at late
      refine rest m (n-132*H) n (by omega) (by omega) (by omega) (by omega) nN fun i x y => ?_
      have s1 := C.stand ages (m := m) (i := i) (by omega) (by omega) (by omega) y nN h1
      have s2 := C.stand ages (m := m-1) (i := i) (by omega) (by omega) (by omega) y nN h2
      have g1 := ages m i (by omega) (by omega) (by omega) (by omega) s1.1
      have g2 := ages (m-1) i (by omega) (by omega) (by omega) (by omega) s2.1
      refine ⟨⟨s1.1,by omega⟩,⟨s2.1,by omega⟩,fun h3 => ?_⟩
      have mQ : m+1 ≤ Q := by
        by_contra no
        obtain rfl : m = Q := by omega
        exact C.edge i h3
      have g3 := ages (m+1) i (by omega) mQ (by omega) (by omega) h3
      by_cases top : U ≤ age (m+1) i+1
      · exact .inl top
      · refine .inr (.inl ⟨by omega,ih (m+1) (by omega) (by omega) i (by omega) (by omega) h3 (by omega) ?_ ?_⟩)
        · rw [Nat.add_sub_cancel]; exact s1.1
        · rw [Nat.add_sub_cancel]; omega
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ kQ n late nN here
    rw [show (k+1)*(132*H) = k*(132*H)+132*H by ring] at late
    by_contra low
    have gn := ages (k+1) n (by omega) kQ (by omega) nN here
    have all : ∀ i, n-132*H ≤ i → i ≤ n → on (k+1) i ∧ age (k+1) i+2 = U := fun i x y => by
      have s := C.stand ages (m := k+1) (i := i) (by omega) kQ (by omega) y nN here
      have := ages (k+1) i (by omega) kQ (by omega) (by omega) s.1
      exact ⟨s.1,by omega⟩
    have free : ∀ i, n-132*H ≤ i → i ≤ n → loose (k+1) i := fun i x y => by
      have ai := all i x y
      refine go (k+1) i (by omega) kQ (by omega) (by omega) ai.1 ai.2 (fun h3 => ?_) (fun h => ?_) (fun e r => ?_)
      · have mQ : k+1+1 ≤ Q := by
          by_contra no
          obtain rfl : k+1 = Q := by omega
          exact C.edge i h3
        have g3 := ages (k+1+1) i (by omega) mQ (by omega) (by omega) h3
        by_cases top : U ≤ age (k+1+1) i+1
        · exact .inl top
        · have mul : (Q+1-(k+1+1))*(132*H) ≤ Q*(132*H) := Nat.mul_le_mul_right _ (by omega)
          refine .inr (.inl ⟨by omega,first (Q+1-(k+1+1)) (k+1+1) (by omega) (by omega) i (by omega) (by omega) h3 (by omega) ?_ ?_⟩)
          · rw [Nat.add_sub_cancel]; exact ai.1
          · rw [Nat.add_sub_cancel]; exact ai.2
      · rw [Nat.add_sub_cancel] at h ⊢
        rcases Nat.eq_zero_or_pos k with k0|k1
        · subst k0; exact (C.zero i h).elim
        · exact .inl (ih k1 (by omega) i (by omega) (by omega) h)
      · exact .inl (rootAge i (by omega) (by omega) r)
    have an := all n (by omega) le_rfl
    have a0 := all (n-132*H) le_rfl (by omega)
    have a1 := all (n-66*H) (by omega) (by omega)
    have T1 := C.ticks (k+1) (n-132*H) (n-66*H) (by omega) (by omega) (fun i x y => (all i x (by omega)).1) (by omega) (by omega)
    have := T1.settle 66 (n-66*H) (by omega) le_rfl
    have := C.fresh (k+1) (n-132*H) (by omega) (by omega) a0.1
    have T2 := C.ticks (k+1) (n-66*H) n (by omega) nN (fun i x y => (all i (by omega) y).1) (by omega) (by omega)
    obtain ⟨u,pu,un,no⟩ := T2.fire (by omega) (by omega) (C.owes (k+1) n)
    exact no (free u (by omega) un)

/-- The gate of a part of the cells: the others which stand are far from the turn. -/
theorem gate_sub {on' : ℕ → ℕ → Prop} {root' : ℕ → Prop} (sub : ∀ m i, on' m i → on m i)
    (out : ∀ m k i, i ≤ N → on' m i → age m i+2 = U → on k i → ¬on' k i → age k i+3 < U)
    (rt : ∀ m i, on' m i → age m i+2 = U → root i → ¬root' i → age 0 i+3 < U) :
    ∃ set : ℕ → ℕ → Prop,
    (∀ m i, 1 ≤ m → m ≤ Q → 2*H ≤ i → i ≤ N → on' m i → age m i+2 = U → (on' (m+1) i → U ≤ age (m+1) i+1 ∨ (age (m+1) i+2 = U ∧ set (m+1) i) ∨ age (m+1) i+3 < U) →
      (on' (m-1) i → U ≤ age (m-1) i+1 ∨ age (m-1) i+3 < U) → (m = 1 → root' i → U ≤ age 0 i+1 ∨ age 0 i+3 < U) → loose m i) ∧
    (∀ m b c, 1 ≤ m → m ≤ Q → 2*H ≤ b → b+132*H ≤ c → c ≤ N →
      (∀ i, b ≤ i → i ≤ c → (on' m i ∧ age m i+2 = U) ∧ (on' (m-1) i ∧ age (m-1) i+2 = U) ∧
        (on' (m+1) i → U ≤ age (m+1) i+1 ∨ (age (m+1) i+2 = U ∧ set (m+1) i) ∨ age (m+1) i+3 < U)) → set m c) := by
  obtain ⟨set,go,rest⟩ := C.gate
  refine ⟨set,fun m i m1 mQ iH iN h low o1 o2 o3 => go m i m1 mQ iH iN (sub m i h) low (fun q => ?_) (fun q => ?_) (fun e q => ?_),
    fun m b c m1 mQ bH bc cN al => rest m b c m1 mQ bH bc cN fun i x y => ?_⟩
  · by_cases q' : on' (m+1) i
    · exact o1 q'
    · exact .inr (.inr (out m _ i iN h low q q'))
  · by_cases q' : on' (m-1) i
    · exact o2 q'
    · exact .inr (out m _ i iN h low q q')
  · by_cases q' : root' i
    · exact o3 e q'
    · exact .inr (rt m i h low q q')
  · obtain ⟨⟨h1,a1⟩,⟨h2,a2⟩,h3⟩ := al i x y
    refine ⟨⟨sub _ _ h1,a1⟩,⟨sub _ _ h2,a2⟩,fun q => ?_⟩
    by_cases q' : on' (m+1) i
    · exact h3 q'
    · exact .inr (.inr (out m _ i (by omega) h1 a1 q q'))

/-- **No arm cell is left.** After the last level, the agreement and one more burning time the strip has no arm cell. -/
theorem extinct {B0 : ℕ} (base : ∀ m n, n ≤ N → on m n → B0 ≤ age m n)
    (rootAge : ∀ A n, B0+A < U → due Q A 0*H ≤ n → n ≤ N → root n → B0+A ≤ age 0 n) (BU : B0 < U) {m n : ℕ} (m1 : 1 ≤ m)
    (mQ : m ≤ Q) (late : due Q (U-1-B0) Q*H+264*(Q*H)+267*H ≤ n) (nN : n ≤ N) : ¬on m n := by
  intro here
  have e264 : Q*(132*H)+Q*(132*H) = 264*(Q*H) := by ring
  have V2 : 2*H ≤ due Q (U-1-B0) Q*H := Nat.mul_le_mul_right H (due_two Q _ _)
  have ages : ∀ m n, 1 ≤ m → m ≤ Q → due Q (U-1-B0) Q*H ≤ n → n ≤ N → on m n → U ≤ age m n+2 := by
    intro m n m1 mQ late nN h
    by_cases top : B0+2 ≤ U
    · have k := C.climbs base rootAge (U-2-B0) (by omega) m m1 mQ n ?_ nN h
      · omega
      · refine le_trans (Nat.mul_le_mul_right H ?_) late
        have e1 := due_out Q (U-2-B0) Q
        rw [show U-2-B0+1 = U-1-B0 by omega] at e1
        have := due_mono Q (U-2-B0) (show m ≤ Q+1 by omega)
        omega
    · have := base m n nN h
      omega
  have rt : ∀ n, due Q (U-1-B0) Q*H ≤ n → n ≤ N → root n → U ≤ age 0 n+1 := by
    intro n late nN h
    have := rootAge (U-1-B0) n (by omega) (le_trans (Nat.mul_le_mul_right H (due_mono Q _ (Nat.zero_le _))) late) nN h
    omega
  have key := C.turned V2 ages rt m m1 mQ (n-267*H)
  have mul : m*(132*H) ≤ Q*(132*H) := Nat.mul_le_mul_right _ mQ
  have s := C.stand ages (i := n-267*H) m1 mQ (by omega) (by omega) nN here
  have a := key (by omega) (by omega) s.1
  have b := C.burnt m (n-267*H) n (by omega) nN (fun i x y => (C.stand ages (i := i) m1 mQ (by omega) y nN here).1)
  have c := C.cap m (n-267*H) s.1
  omega

end Climb
end
end Gacs.Paper.SteadyBirth
