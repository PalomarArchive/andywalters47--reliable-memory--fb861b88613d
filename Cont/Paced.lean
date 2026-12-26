module

public import Cont.ExtinctB
public import Cont.RowclockA

/-! **One clock for a row and its two arms.** The arm induction of `ExtinctB` (132 dwells for an age, 66 for a pitch) beside
the clock of the row (`RowclockA`). An end member of the row may be held by its own arm cell which is one age behind; the arm cells
climb behind the ends, so the hold is short. No condition on what stands beside the ends is left. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
noncomputable section

namespace Climb
variable {H Q U N : ℕ} {on : ℕ → ℕ → Prop} {age owe : ℕ → ℕ → ℕ} {root : ℕ → Prop} {old loose : ℕ → ℕ → Prop}
variable (C : Climb H Q U N on age owe root old loose)
include C

/-- **The ages climb.** From date `due Q A m` (in dwells) the arm cells at pitch m are A ages above the base. -/
theorem climbs_paced {B0 : ℕ} (base : ∀ m n, n ≤ N → on m n → B0 ≤ age m n)
    :
    ∀ A, B0+A+1 < U → (∀ A' n, A' ≤ A → due Q A' 0*H ≤ n → n ≤ N → root n → B0+A' ≤ age 0 n) → ∀ m, 1 ≤ m → m ≤ Q → ∀ n, due Q A m*H ≤ n → n ≤ N → on m n → B0+A ≤ age m n := by
  intro A
  induction A with
  | zero => intro _ _ m _ _ n _ nN h; exact base m n nN h
  | succ A ih =>
    intro AU rootAge m
    induction m with
    | zero => intro h; omega
    | succ k ihk =>
      intro _ kQ n late nN here
      have ihA := ih (by omega) fun A' n l => rootAge A' n (by omega)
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
          have := rootAge (A+1) i le_rfl x y z
          omega
      · intro i x y z
        by_cases e : k+1 = Q
        · rw [e] at z
          exact (C.edge i z).elim
        · exact ihA (k+1+1) (by omega) (by omega) i x y z

end Climb

/-- The record of a row with its two arms. The arm of side b is a `Climb`, its pitch 0 is the end member of the row on that side,
from every date S on. `free`: nothing holds a cell of the row whose inner neighbour is ahead, whose outer neighbour in the row is level,
and which is level with the first arm cell if it is an end. `old b i`: beside the end on side b stands a cell of another kind at the
last age; it holds an end of age 0, and it burns out soon. -/
structure Kept132 (H Q c U N : ℕ) (age : ℕ → ℕ → ℕ) (loose : ℕ → ℕ → Prop) (on : Bool → ℕ → ℕ → Prop) (wing : Bool → ℕ → ℕ → ℕ)
    (old : Bool → ℕ → Prop) : Prop where
  mono : ∀ k a b, k < Q → a ≤ b → b ≤ N → age k a ≤ age k b
  stall : ∀ k a b, k < Q → a+132*H ≤ b → b ≤ N → age k b = age k a → age k b+1 < U →
    ∃ i, a+66*H ≤ i ∧ i ≤ b ∧ ¬loose k i
  free : ∀ k i, k < Q → i ≤ N → age k i+1 < U →
    (k+1 < Q → if k < c then age k i+1 ≤ age (k+1) i else age k i ≤ age (k+1) i) →
    (1 ≤ k → if c < k then age k i+1 ≤ age (k-1) i else age k i ≤ age (k-1) i) →
    (k = 0 → on false 1 i → age k i ≤ wing false 1 i) → (k+1 = Q → on true 1 i → age k i ≤ wing true 1 i) →
    (k = 0 → age k i = 0 → ¬old false i) → (k+1 = Q → age k i = 0 → ¬old true i) → loose k i
  short : ∀ b i n, old b i → i+267*H ≤ n → n ≤ i+1000*H → n ≤ N → ¬old b n
  arm : ∀ b S, S ≤ N → ∃ owe root old loose', Climb H Q U (N-S) (fun m n => on b m (S+n)) (fun m n => wing b m (S+n)) owe root old loose'
  root : ∀ b n, n ≤ N → wing b 0 n = age (if b then Q-1 else 0) n

namespace Kept132
variable {H Q c U N : ℕ} {age : ℕ → ℕ → ℕ} {loose : ℕ → ℕ → Prop} {on : Bool → ℕ → ℕ → Prop} {wing : Bool → ℕ → ℕ → ℕ}
  {old : Bool → ℕ → Prop}

/-- The slack of the row for its arms. -/
def slack (Q A : ℕ) : ℕ := 2+670*min (A-1) Q

theorem slack_mono (Q A : ℕ) : slack Q A ≤ slack Q (A+1) := by
  unfold slack
  have : min (A-1) Q ≤ min (A+1-1) Q := min_le_min (by omega) le_rfl
  omega

variable (R : Kept132 H Q c U N age loose on wing old)
include R

/-- The first arm cell on the side b is A ages up in time, if the end member has kept the schedule up to A. -/
theorem first_arm {B0 A k : ℕ} {b : Bool} (cQ : c < Q) (kb : k = if b then Q-1 else 0) (AU : B0+A+1 < U)
    (base' : ∀ b m n, n ≤ N → on b m n → B0 ≤ wing b m n)
    (ih : ∀ A', A' ≤ A → ∀ n, (132*A'+66*gap c k+slack Q A')*H ≤ n → n ≤ N → B0+A' ≤ age k n) {i : ℕ}
    (late : (132*A+66*gap c k+slack Q (A+1)+66)*H ≤ i) (iN : i ≤ N) (here : on b 1 i) : B0+A ≤ wing b 1 i := by
  have e0 : (132*A+66*gap c k+slack Q (A+1)+66)*H = 66*gap c k*H+due Q A 1*H := by
    rw [← Nat.add_mul]
    congr 1
    unfold slack due
    rw [show A+1-1 = A by omega]
    omega
  obtain ⟨owe,rt,old',l',C⟩ := R.arm b (66*gap c k*H) (by omega)
  have key := C.climbs_paced (B0 := B0) (fun m n nN h => base' b m _ (by omega) h) A AU (fun A' n A'A lo nN _ => by
    rw [R.root b _ (by omega),← kb]
    refine ih A' A'A _ ?_ (by omega)
    have : (132*A'+66*gap c k+slack Q A')*H = 66*gap c k*H+due Q A' 0*H := by
      rw [← Nat.add_mul]
      congr 1
      unfold slack due
      rw [show A'+0-1 = A'-1 by omega]
      omega
    omega) 1 le_rfl (by omega) (i-66*gap c k*H) (by omega) (by omega)
  rw [show 66*gap c k*H+(i-66*gap c k*H) = i by omega] at key
  exact key here

/-- **The ages of the row climb, with the arms.** -/
theorem climbs {B0 : ℕ} (cQ : c < Q) (B1 : 1 ≤ B0) (base : ∀ k n, k < Q → n ≤ N → B0 ≤ age k n)
    (base' : ∀ b m n, n ≤ N → on b m n → B0 ≤ wing b m n) :
    ∀ A, B0+A < U → ∀ k, k < Q → ∀ n, (132*A+66*gap c k+slack Q A)*H ≤ n → n ≤ N → B0+A ≤ age k n := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A' ih' =>
    rcases A' with _|A
    · intro _ k kQ n _ nN; exact base k n kQ nN
    intro AU
    have ihs : ∀ A', A' ≤ A → ∀ k, k < Q → ∀ n, (132*A'+66*gap c k+slack Q A')*H ≤ n → n ≤ N → B0+A' ≤ age k n :=
      fun A' h => ih' A' (by omega) (by omega)
    have ihA := ihs A le_rfl
    have sm := slack_mono Q A
    generalize es : slack Q (A+1) = s at *
    have key : ∀ d k, k < Q → gap c k = d → ∀ n, (132*(A+1)+66*d+s)*H ≤ n → n ≤ N → B0+(A+1) ≤ age k n := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
      intro k kQ e n late nN
      by_contra low
      have split : (132*(A+1)+66*d+s)*H = (132*A+66*d+s)*H+132*H := by ring
      have mid : (132*A+66*d+s+66)*H = (132*A+66*d+s)*H+66*H := by ring
      have own : ∀ i, (132*A+66*d+s)*H ≤ i → i ≤ N → B0+A ≤ age k i := fun i x y =>
        ihA k kQ i ((Nat.mul_le_mul_right H (by rw [e]; omega)).trans x) y
      have o0 := own _ le_rfl (by omega)
      have m0 := R.mono k ((132*A+66*d+s)*H) n kQ (by omega) nN
      obtain ⟨i,il,ib,nl⟩ := R.stall k ((132*A+66*d+s)*H) n kQ (by omega) nN (by omega) (by omega)
      have oi := own i (by omega) (by omega)
      have mi := R.mono k i n kQ ib nN
      have arms : ∀ b, k = (if b then Q-1 else 0) → on b 1 i → age k i ≤ wing b 1 i := fun b kb h => by
        have h1 : (132*A+66*gap c k+slack Q (A+1)+66)*H ≤ (132*A+66*d+s+66)*H := Nat.mul_le_mul_right H (by omega)
        have := R.first_arm cQ kb (by omega) base' (fun A' h => ihs A' h k kQ) (i := i) (by omega) (by omega) h
        omega
      refine nl (R.free k i kQ (by omega) (by omega) (fun kq => ?_) (fun k1 => ?_) (fun k0 h => arms false (by simpa using k0) h)
        (fun k0 h => arms true (by change k = Q-1; exact Nat.eq_sub_of_add_eq k0) h) (fun _ h => by omega) (fun _ h => by omega))
      · unfold gap at e
        by_cases kc : k < c
        · rw [ite_eq_left kc]
          have h1 : (132*(A+1)+66*(d-1)+s)*H ≤ (132*A+66*d+s+66)*H := Nat.mul_le_mul_right H (by omega)
          have := ihd (d-1) (by omega) (k+1) kq (by unfold gap; omega) i (by omega) (by omega)
          omega
        · rw [ite_eq_right kc]
          have h1 : (132*A+66*gap c (k+1)+slack Q A)*H ≤ (132*A+66*d+s+66)*H := Nat.mul_le_mul_right H (by unfold gap; omega)
          have := ihA (k+1) kq i (by omega) (by omega)
          omega
      · unfold gap at e
        by_cases kc : c < k
        · rw [ite_eq_left kc]
          have h1 : (132*(A+1)+66*(d-1)+s)*H ≤ (132*A+66*d+s+66)*H := Nat.mul_le_mul_right H (by omega)
          have := ihd (d-1) (by omega) (k-1) (by omega) (by unfold gap; omega) i (by omega) (by omega)
          omega
        · rw [ite_eq_right kc]
          have h1 : (132*A+66*gap c (k-1)+slack Q A)*H ≤ (132*A+66*d+s+66)*H := Nat.mul_le_mul_right H (by unfold gap; omega)
          have := ihA (k-1) (by omega) i (by omega) (by omega)
          omega
    intro k kQ n late nN
    exact key (gap c k) k kQ rfl n late nN

/-- **The first age.** After a short time no cell of the row has age 0. -/
theorem first_age (c1 : 1 ≤ c) (c2 : c+1 < Q) (U2 : 1 < U) : ∀ k, k < Q → ∀ n, (66*gap c k+1100)*H ≤ n → n ≤ N → 1 ≤ age k n := by
  -- the cells which are not ends
  have inside : ∀ d k, k < Q → gap c k = d → (k ≠ 0 ∧ k+1 ≠ Q) → ∀ n, (132+66*d)*H ≤ n → n ≤ N → 1 ≤ age k n := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
    intro k kQ e ne n late nN
    by_contra low
    have split : (132+66*d)*H = 66*d*H+132*H := by ring
    have mid : (66*d+66)*H = 66*d*H+66*H := by ring
    have m0 := R.mono k (66*d*H) n kQ (by omega) nN
    obtain ⟨i,il,ib,nl⟩ := R.stall k (66*d*H) n kQ (by omega) nN (by omega) (by omega)
    have mi := R.mono k i n kQ ib nN
    refine nl (R.free k i kQ (by omega) (by omega) (fun kq => ?_) (fun k1 => ?_) (fun h => absurd h ne.1) (fun h => absurd h ne.2)
      (fun h => absurd h ne.1) (fun h => absurd h ne.2))
    · unfold gap at e
      by_cases kc : k < c
      · rw [ite_eq_left kc]
        have h1 : (132+66*(d-1))*H ≤ (66*d+66)*H := Nat.mul_le_mul_right H (by omega)
        have := ihd (d-1) (by omega) (k+1) kq (by unfold gap; omega) (by omega) i (by omega) (by omega)
        omega
      · rw [ite_eq_right kc]; omega
    · unfold gap at e
      by_cases kc : c < k
      · rw [ite_eq_left kc]
        have h1 : (132+66*(d-1))*H ≤ (66*d+66)*H := Nat.mul_le_mul_right H (by omega)
        have := ihd (d-1) (by omega) (k-1) (by omega) (by unfold gap; omega) (by omega) i (by omega) (by omega)
        omega
      · rw [ite_eq_right kc]; omega
  intro k kQ n late nN
  by_cases ne : k ≠ 0 ∧ k+1 ≠ Q
  · have : (132+66*gap c k)*H ≤ (66*gap c k+1100)*H := Nat.mul_le_mul_right H (by omega)
    exact inside _ k kQ rfl ne n (by omega) nN
  by_contra low
  generalize e : gap c k = d at late
  have split : (66*d+1100)*H = 66*d*H+1100*H := by ring
  -- in each stretch of 132 dwells the end is held by an old cell
  have ph : ∀ T, 66*d*H ≤ T → T+132*H ≤ n → ∃ i, T ≤ i ∧ i ≤ T+132*H ∧ ((k = 0 ∧ old false i) ∨ (k+1 = Q ∧ old true i)) := by
    intro T T0 Tn
    have m0 := R.mono k T n kQ (by omega) nN
    have m1 := R.mono k (T+132*H) n kQ (by omega) nN
    obtain ⟨i,il,ib,nl⟩ := R.stall k T (T+132*H) kQ le_rfl (by omega) (by omega) (by omega)
    have mi := R.mono k i n kQ (by omega) nN
    refine ⟨i,by omega,ib,?_⟩
    by_contra no
    rw [not_or,not_and,not_and] at no
    have mid : (66*d+66)*H = 66*d*H+66*H := by ring
    refine nl (R.free k i kQ (by omega) (by omega) (fun kq => ?_) (fun k1 => ?_) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun h _ => no.1 h) (fun h _ => no.2 h))
    · unfold gap at e
      by_cases kc : k < c
      · rw [ite_eq_left kc]
        have h1 : (132+66*(d-1))*H ≤ (66*d+66)*H := Nat.mul_le_mul_right H (by omega)
        have := inside (d-1) (k+1) kq (by unfold gap; omega) (by omega) i (by omega) (by omega)
        omega
      · rw [ite_eq_right kc]; omega
    · unfold gap at e
      by_cases kc : c < k
      · rw [ite_eq_left kc]
        have h1 : (132+66*(d-1))*H ≤ (66*d+66)*H := Nat.mul_le_mul_right H (by omega)
        have := inside (d-1) (k-1) (by omega) (by unfold gap; omega) (by omega) i (by omega) (by omega)
        omega
      · rw [ite_eq_right kc]; omega
  obtain ⟨i1,a1,b1,o1⟩ := ph _ le_rfl (by omega)
  obtain ⟨i2,a2,b2,o2⟩ := ph (i1+267*H) (by omega) (by omega)
  have s12 := fun b (h : old b i1) => R.short b i1 i2 h (by omega) (by omega) (by omega)
  rcases o1 with o1|o1 <;> rcases o2 with o2|o2
  · exact s12 _ o1.2 o2.2
  · have := o1.1; have := o2.1; omega
  · have := o1.1; have := o2.1; omega
  · exact s12 _ o1.2 o2.2

end Kept132
end
end Gacs.Paper.SteadyBirth
