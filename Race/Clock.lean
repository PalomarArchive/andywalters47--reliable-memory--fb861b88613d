module

public import Race.Alone

/-! §§13.2, 14.6. The clock of a whole home, with whole numbers only. A cell x stands at the distance |x| from the center. It
has an age A, a wait W, a timer T and a bit B, and acts at its own dates. This file shows what the rule gives for such a row:
two next cells keep ages which fit, the timer of a cell never runs out, and the row does not lose more than a few widths for each
toss of the center. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
set_option maxHeartbeats 650000

/-- A row with its dates. -/
structure Row where
  h : ℕ
  lo : ℕ
  K : ℕ
  L : ℕ
  X : ℤ → Prop
  A : ℤ → ℕ → ℕ
  W : ℤ → ℕ → ℕ
  T : ℤ → ℕ → ℕ
  B : ℤ → ℕ → Bool
  G : ℕ → Prop
  Wr : ℤ → ℕ → Prop

namespace Row
variable (S : Row)

/-- The next cell toward the center. -/
def inr (x : ℤ) : ℤ := x - x.sign

/-- The ages of two next cells fit. -/
def lay (m : ℕ) : Prop := ∀ x, S.X x → x ≠ 0 → S.A x m ≤ S.A (inr x) m ∧ S.A (inr x) m ≤ S.A x m + 1
/-- The bits beside x are the bit of x. -/
def calm (x : ℤ) (m : ℕ) : Prop := (x ≠ 0 → S.B (inr x) m = S.B x m) ∧ ∀ y, S.X y → y ≠ 0 → inr y = x → S.B y m = S.B x m
/-- The ages beside x allow one more age. -/
def clear (x : ℤ) (m : ℕ) : Prop := (x ≠ 0 → S.A x m + 1 ≤ S.A (inr x) m) ∧ ∀ y, S.X y → y ≠ 0 → inr y = x → S.A x m ≤ S.A y m

/-- The cells after x wait at the last age but one. -/
def ready (x : ℤ) (m : ℕ) : Prop := ∀ y, S.X y → y ≠ 0 → inr y = x → S.A y m = S.K ∧ S.W y m = 2

/-- One call of x, with a read at m and the new record at v. -/
structure Act (x : ℤ) (m v : ℕ) : Prop where
  age : S.A x v = S.A x m ∨ S.A x v = S.A x m + 1 ∧ S.W x m = 1 ∧ S.W x v = 132 ∧ S.A x m < S.K ∧ (S.calm x m → S.clear x m)
  fire : S.A x m < S.K → S.W x m = 1 → S.calm x m → S.clear x m → S.A x v = S.A x m + 1
  high : 65 < S.W x m → S.W x v + 1 = S.W x m
  low : 1 < S.W x m → S.W x m ≤ 65 → S.A x m < S.K → S.W x v + 1 = S.W x m ∨ S.W x v = 65 ∧ ¬(S.calm x m ∧ S.clear x m)
  one : S.W x m = 1 → S.A x m < S.K → S.W x v = 132 ∧ S.A x v = S.A x m + 1 ∨ S.W x v = 65 ∧ S.A x v = S.A x m
  stuck : S.calm x m → ¬S.clear x m → S.W x m ≤ 65 → S.A x m < S.K → S.W x v = 65 ∧ S.A x v = S.A x m
  still : S.A x m = S.K → S.W x v ≤ S.W x m
  slow : S.W x m ≤ S.W x v + 1
  peak : S.A x m = S.K → (3 < S.W x m → S.W x v + 1 = S.W x m) ∧ (S.W x m = 3 → S.W x v = 2 ∧ S.ready x m ∨ S.W x v = 3 ∧ ¬S.ready x m) ∧
    (S.W x m = 2 → (x ≠ 0 → S.W x v = 2) ∧ (x = 0 → S.W x v = 1))
  timer : S.calm x m → S.T x v = 264
  drop : S.T x v = 264 ∨ S.T x v + 1 = S.T x m
  toss : x = 0 → S.B x v = S.B x m ∨ S.W x m = 129 ∧ S.G (S.A x m)
  bit : x ≠ 0 → S.B x v = S.B (inr x) m

/-- The dates a … n of the row. Reads are at a or later when the record is written after a+h. -/
structure Ok (a n : ℕ) : Prop where
  pos : 0 < S.h
  ratio : 2*S.h ≤ 3*S.lo
  inner : ∀ x, S.X x → x ≠ 0 → S.X (inr x)
  bound : ∀ x, S.X x → x.natAbs ≤ S.L
  rest : ∀ x v, S.X x → a ≤ v → v < n → ¬S.Wr x v →
    S.A x (v+1) = S.A x v ∧ S.W x (v+1) = S.W x v ∧ S.T x (v+1) = S.T x v ∧ S.B x (v+1) = S.B x v
  call : ∀ x v, S.X x → a + S.h ≤ v → v < n → S.Wr x v → ∃ m, a ≤ m ∧ m ≤ v ∧ v+1 ≤ m+S.h ∧
    (∀ w, m ≤ w → w ≤ v → S.A x w = S.A x v ∧ S.W x w = S.W x v ∧ S.T x w = S.T x v ∧ S.B x w = S.B x v) ∧ (S.lay m → S.Act x m (v+1))
  gap : ∀ x u v, S.X x → a ≤ u → u < v → v < n → S.Wr x u → S.Wr x v → u + S.lo ≤ v
  busy : ∀ x u, S.X x → a ≤ u → u + S.h ≤ n → ∃ v, u ≤ v ∧ v < u + S.h ∧ S.Wr x v
  range : ∀ x v, S.X x → a ≤ v → v ≤ n → 1 ≤ S.W x v ∧ S.W x v ≤ 132
  top : ∀ x v, S.X x → a ≤ v → v ≤ n → S.A x v ≤ S.K

variable {S} {a p s n u v m c : ℕ} {x y : ℤ} {β β₀ : Bool}

theorem Ok.less (ok : S.Ok a n) (h : v ≤ n) : S.Ok a v where
  pos := ok.pos
  ratio := ok.ratio
  inner := ok.inner
  bound := ok.bound
  rest := fun x w a b c => ok.rest x w a b (by omega)
  call := fun x w a b c => ok.call x w a b (by omega)
  gap := fun x u w a b c d => ok.gap x u w a b c (by omega)
  busy := fun x u a b c => ok.busy x u a b (by omega)
  range := fun x w a b c => ok.range x w a b (by omega)
  top := fun x w a b c => ok.top x w a b (by omega)

theorem inr_abs (h : x ≠ 0) : (inr x).natAbs + 1 = x.natAbs := by
  unfold inr
  rcases lt_or_gt_of_ne h with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

/-- What the row has at the start of an interval. The dates p … s, with s = p+h, have one bit β₀, but at s the center may have a new one. -/
structure Base (S : Row) (p : ℕ) (β β₀ : Bool) : Prop where
  lay : ∀ v, p ≤ v → v ≤ p+S.h → S.lay v
  bits : ∀ x v, S.X x → x ≠ 0 → p ≤ v → v ≤ p+S.h → S.B x v = β₀
  old : ∀ v, p ≤ v → v < p+S.h → S.B 0 v = β₀
  new : S.B 0 (p+S.h) = β
  grow : ∀ x v, S.X x → p ≤ v → v < p+S.h → S.A x v ≤ S.A x (v+1)
  full : ∀ x, S.X x → 264 ≤ S.T x (p+S.h) ∧ (S.W x (p+S.h) ≤ 64 → S.clear x (p+S.h) ∨ S.A x (p+S.h) = S.K)

section
variable (ok : S.Ok p n) (base : S.Base p β β₀) (still : ∀ v, p+S.h ≤ v → v ≤ n → S.B 0 v = β)
include ok base still

/-- The new bit goes out and stays. -/
theorem wave (flat : ∀ v, p ≤ v → v < n → S.lay v) : ∀ v, p+S.h ≤ v → v ≤ n →
    (∀ m, p+S.h ≤ m → m ≤ v → ∀ x, S.X x → x ≠ 0 → S.B x m = β → S.B (inr x) m = β) ∧
    (∀ m, p+S.h ≤ m → m < v → ∀ x, S.X x → S.B x m = β → S.B x (m+1) = β) := by
  have start : β₀ = β → ∀ x, S.X x → S.B x (p+S.h) = β := by
    intro same x X
    by_cases h : x = 0
    · rw [h]; exact base.new
    · exact (base.bits _ _ X h (by omega) le_rfl).trans same
  have early : ∀ x m, S.X x → p ≤ m → m < p+S.h → S.B x m = β → β₀ = β := by
    intro x m X a b on
    by_cases h : x = 0
    · rw [h,base.old m a b] at on; exact on
    · rw [base.bits x m X h a b.le] at on; exact on
  intro v lo
  induction v,lo using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun m a b x X z on => ?_,fun m a b => by omega⟩
    obtain rfl : m = p+S.h := by omega
    exact start ((base.bits x _ X z (by omega) le_rfl).symm.trans on) _ (ok.inner x X z)
  | succ v lo ih =>
    intro cap
    obtain ⟨one,two⟩ := ih (by omega)
    have keep : ∀ x, S.X x → ∀ u, p+S.h ≤ u → u ≤ v → S.B x u = β → S.B x v = β := by
      intro x X u a b on
      have : ∀ k, u+k ≤ v → S.B x (u+k) = β := by
        intro k
        induction k with
        | zero => exact fun _ => on
        | succ k ih => exact fun h => two (u+k) (by omega) (by omega) x X (ih (by omega))
      have h := this (v-u) (by omega)
      rwa [show u+(v-u) = v by omega] at h
    have next : ∀ x, S.X x → S.B x v = β → S.B x (v+1) = β := by
      intro x X on
      by_cases z : x = 0
      · subst z; exact still _ (by omega) cap
      by_cases w : S.Wr x v
      · obtain ⟨m,am,mv,_,same,act⟩ := ok.call x v X lo (by omega) w
        rw [(act (flat m am (by omega))).bit z]
        have atM : S.B x m = β := (same m le_rfl mv).2.2.2.trans on
        by_cases e : m < p+S.h
        · have eq := early x m X am e atM
          by_cases h : inr x = 0
          · rw [h,base.old m am e]; exact eq
          · rw [base.bits _ m (ok.inner x X z) h am (by omega)]; exact eq
        · exact one m (by omega) mv x X z atM
      · rw [(ok.rest x v X (by omega) (by omega) w).2.2.2]; exact on
    refine ⟨fun m a b x X z on => ?_,fun m a b x X on => ?_⟩
    · rcases Nat.lt_or_ge v m with top|low
      · obtain rfl : m = v+1 := by omega
        have I := ok.inner x X z
        by_cases w : S.Wr x v
        · obtain ⟨m,am,mv,_,same,act⟩ := ok.call x v X lo (by omega) w
          rw [(act (flat m am (by omega))).bit z] at on
          by_cases e : m < p+S.h
          · exact next _ I (keep _ I _ le_rfl lo (start (early _ m I am e on) _ I))
          · exact next _ I (keep _ I m (by omega) mv on)
        · rw [(ok.rest x v X (by omega) (by omega) w).2.2.2] at on
          exact next _ I (one v lo le_rfl x X z on)
      · exact one m a low x X z on
    · rcases Nat.lt_or_ge m v with low|top
      · exact two m a low x X on
      · obtain rfl : m = v := by omega
        exact next x X on

theorem keeps (flat : ∀ v, p ≤ v → v < n → S.lay v) (X : S.X x) (a : p+S.h ≤ u) (b : u ≤ v) (c : v ≤ n) (on : S.B x u = β) :
    S.B x v = β := by
  have two := (wave ok base still flat n (by omega) le_rfl).2
  have : ∀ k, u+k ≤ v → S.B x (u+k) = β := by
    intro k
    induction k with
    | zero => exact fun _ => on
    | succ k ih => exact fun h => two (u+k) (by omega) (by omega) x X (ih (by omega))
  have h := this (v-u) (by omega)
  rwa [show u+(v-u) = v by omega] at h

theorem delay (flat : ∀ v, p ≤ v → v < n → S.lay v) (X : S.X x) (z : x ≠ 0) (a : p+S.h ≤ u) (b : u+2*S.h ≤ n) (on : S.B (inr x) u = β) :
    S.B x (u+2*S.h) = β := by
  obtain ⟨v,lo,hi,w⟩ := ok.busy x (u+S.h) X (by omega) (by omega)
  obtain ⟨m,am,mv,near,_,act⟩ := ok.call x v X (by omega) (by omega) w
  refine keeps ok base still flat X (u:=v+1) (by omega) (by omega) b ?_
  rw [(act (flat m am (by omega))).bit z]
  exact keeps ok base still flat (ok.inner x X z) a (by omega) (by omega) on

theorem reach (flat : ∀ v, p ≤ v → v < n → S.lay v) : ∀ k x, S.X x → x.natAbs = k → p+S.h+2*k*S.h ≤ n → S.B x (p+S.h+2*k*S.h) = β := by
  intro k
  induction k with
  | zero =>
    intro x _ h _
    obtain rfl : x = 0 := by omega
    rw [show p+S.h+2*0*S.h = p+S.h by ring]; exact base.new
  | succ k ih =>
    intro x X h room
    have z : x ≠ 0 := by omega
    have e : p+S.h+2*(k+1)*S.h = p+S.h+2*k*S.h+2*S.h := by ring
    rw [e] at room ⊢
    exact delay ok base still flat X z (by omega) room (ih _ (ok.inner x X z) (by have := inr_abs z; omega) (by omega))
end

/-- The first date with the new bit. -/
noncomputable def first (S : Row) (s : ℕ) (β : Bool) (x : ℤ) : ℕ := sInf {w | s ≤ w ∧ S.B x w = β}

theorem first_le (h : s ≤ m) (on : S.B x m = β) : S.first s β x ≤ m ∧ s ≤ S.first s β x ∧ S.B x (S.first s β x) = β :=
  ⟨Nat.sInf_le ⟨h,on⟩,(Nat.sInf_mem (⟨m,h,on⟩ : {w | s ≤ w ∧ S.B x w = β}.Nonempty))⟩

def src (x : ℤ) : ℤ := if x = 0 then 0 else inr x

section
variable (ok : S.Ok p n) (base : S.Base p β β₀) (still : ∀ v, p+S.h ≤ v → v ≤ n → S.B 0 v = β)
include ok base still

/-- The bits beside x differ only in one short time after the new bit came to the cell before x. -/
theorem window (flat : ∀ v, p ≤ v → v < n → S.lay v) (X : S.X x) (a : p+S.h ≤ m) (b : m ≤ n) (no : ¬S.calm x m) :
    S.first (p+S.h) β (src x) ≤ m ∧ m < S.first (p+S.h) β (src x) + 4*S.h ∧ S.first (p+S.h) β (src x) ≤ p+S.h+2*S.L*S.h := by
  have one := (wave ok base still flat n (by omega) le_rfl).1
  have pos := ok.pos
  have late : ∀ y, S.X y → y ≠ 0 → ∀ u, p+S.h ≤ u → S.B (inr y) u = β → S.B y m ≠ β → m < u+2*S.h := by
    intro y Y z u hu on off
    by_contra! h
    exact off (keeps ok base still flat Y (by omega) h b (delay ok base still flat Y z hu (by omega) on))
  have bool : ∀ q r : Bool, q ≠ r → r ≠ β → q = β := by intro q r; cases q <;> cases r <;> cases β <;> decide
  have cap : ∀ y, S.X y → S.B y m = β → S.first (p+S.h) β y ≤ p+S.h+2*S.L*S.h := by
    intro y Y on
    have hy := ok.bound y Y
    have small : 2*y.natAbs*S.h ≤ 2*S.L*S.h := Nat.mul_le_mul_right _ (by omega)
    rcases Nat.lt_or_ge n (p+S.h+2*y.natAbs*S.h) with h|h
    · have := (first_le a on).1; omega
    · have := (first_le (s:=p+S.h) (by omega) (reach ok base still flat _ y Y rfl h)).1; omega
  -- the bit is there in the cell before x
  have key : S.B (src x) m = β ∧ (S.B x m ≠ β ∧ x ≠ 0 ∨ S.B x m = β ∧ ∃ y, S.X y ∧ y ≠ 0 ∧ inr y = x ∧ S.B y m ≠ β) := by
    unfold calm at no
    rw [not_and_or] at no
    rcases no with h|h
    · push Not at h
      obtain ⟨z,ne⟩ := h
      have off : S.B x m ≠ β := fun on => ne ((one m a b x X z on).trans on.symm)
      refine ⟨?_,.inl ⟨off,z⟩⟩
      rw [src,ite_eq_right z]; exact bool _ _ ne off
    · push Not at h
      obtain ⟨y,Y,z,at',ne⟩ := h
      have off : S.B y m ≠ β := fun on => ne (on.trans (at' ▸ one m a b y Y z on).symm)
      have on : S.B x m = β := bool _ _ ne.symm off
      refine ⟨?_,.inr ⟨on,y,Y,z,at',off⟩⟩
      unfold src
      split_ifs with zero
      · rw [←zero]; exact on
      · exact one m a b x X zero on
  obtain ⟨at',rest⟩ := key
  have SX : S.X (src x) := by unfold src; split_ifs with z; exacts [z ▸ X,ok.inner x X z]
  obtain ⟨f1,f2,f3⟩ := first_le a at'
  refine ⟨f1,?_,cap _ SX at'⟩
  rcases rest with ⟨off,z⟩|⟨on,y,Y,z,at'',off⟩
  · have : src x = inr x := ite_eq_right z
    rw [this] at f1 f2 f3 ⊢
    have := late x X z _ f2 f3 off
    omega
  · obtain ⟨g1,g2,g3⟩ := first_le a on
    have h1 := late y Y z _ g2 (by rw [at'']; exact g3) off
    have h2 : S.first (p+S.h) β x ≤ S.first (p+S.h) β (src x) + 2*S.h := by
      by_cases z : x = 0
      · subst z; exact Nat.le_add_right _ _
      · have e : src x = inr x := ite_eq_right z
        rw [e] at f1 f2 f3 ⊢
        rcases Nat.lt_or_ge m (S.first (p+S.h) β (inr x) + 2*S.h) with h|h
        · omega
        · exact (first_le (by omega) (delay ok base still flat X z f2 (by omega) f3)).1
    omega

/-- After the wave all bits are equal. -/
theorem quietBits (flat : ∀ v, p ≤ v → v < n → S.lay v) (X : S.X x) (a : p+S.h+2*S.L*S.h ≤ m) (b : m ≤ n) : S.B x m = β := by
  have small : 2*x.natAbs*S.h ≤ 2*S.L*S.h := Nat.mul_le_mul_right _ (by have := ok.bound x X; omega)
  exact keeps ok base still flat X (by omega) (by omega) b (reach ok base still flat _ x X rfl (by omega))
end

/-- What a cell x keeps: the number c of calls with another bit beside it is small, its timer and its wait lose no more than c. -/
def Care (S : Row) (s : ℕ) (β : Bool) (x : ℤ) (v : ℕ) : Prop :=
  ∃ c, 264 ≤ S.T x v + c ∧ (S.W x v + c ≤ 64 → S.clear x v ∨ S.A x v = S.K) ∧
    (c = 0 ∨ ∃ w, s ≤ w ∧ w < v ∧ S.Wr x w ∧ (∀ u, w < u → u < v → ¬S.Wr x u) ∧ S.first s β (src x) + (c-1)*S.lo ≤ w ∧
      w < S.first s β (src x) + 5*S.h ∧ S.first s β (src x) ≤ s+2*S.L*S.h)

theorem small (ok : S.Ok p n) (h : u + (c-1)*S.lo ≤ m) (g : m < u+5*S.h) : c ≤ 8 := by
  by_contra! big
  have : 8*S.lo ≤ (c-1)*S.lo := Nat.mul_le_mul_right _ (by omega)
  have := ok.ratio; have := ok.pos
  omega

section
variable (ok : S.Ok p n) (base : S.Base p β β₀) (still : ∀ v, p+S.h ≤ v → v < n → S.B 0 v = β)
include ok base still

theorem hold : ∀ v, p+S.h ≤ v → v ≤ n → (∀ u, p ≤ u → u ≤ v → S.lay u) ∧ (∀ x, S.X x → S.Care (p+S.h) β x v) ∧
    (∀ x, S.X x → ∀ u, p ≤ u → u < v → S.A x u ≤ S.A x (u+1)) := by
  intro v lo
  induction v,lo using Nat.le_induction with
  | base =>
    intro _
    refine ⟨base.lay,fun x X => ⟨0,?_,?_,.inl rfl⟩,fun x X u a b => base.grow x u X a b⟩
    · have := (base.full x X).1; omega
    · exact fun h => (base.full x X).2 (by omega)
  | succ v lo ih =>
    intro cap
    obtain ⟨flat,care,grow⟩ := ih (by omega)
    have okv := ok.less (show v ≤ n by omega)
    have stillv : ∀ w, p+S.h ≤ w → w ≤ v → S.B 0 w = β := fun w a b => still w a (by omega)
    have far : ∀ x, S.X x → ∀ m, p ≤ m → m ≤ v → S.A x m ≤ S.A x v := by
      intro x X m a b
      have : ∀ k, m+k ≤ v → S.A x m ≤ S.A x (m+k) := by
        intro k
        induction k with
        | zero => exact fun _ => le_rfl
        | succ k ih => exact fun h => (ih (by omega)).trans (grow x X (m+k) (by omega) (by omega))
      have := this (v-m) (by omega)
      rwa [show m+(v-m) = v by omega] at this
    -- the call at v
    have call : ∀ x, S.X x → S.Wr x v → ∃ m, p ≤ m ∧ m ≤ v ∧ v+1 ≤ m+S.h ∧ (S.A x m = S.A x v ∧ S.W x m = S.W x v ∧ S.T x m = S.T x v) ∧
        S.Act x m (v+1) := by
      intro x X w
      obtain ⟨m,am,mv,near,same,act⟩ := ok.call x v X lo (by omega) w
      obtain ⟨s1,s2,s3,_⟩ := same m le_rfl mv
      exact ⟨m,am,mv,near,⟨s1,s2,s3⟩,act (flat m am mv)⟩
    have over : ∀ x, S.X x → ∀ m, p ≤ m → m ≤ v → S.A x m = S.A x v → S.clear x m → S.clear x v := by
      intro x X m a b same cl
      refine ⟨fun z => ?_,fun y Y z at' => ?_⟩
      · rw [←same]; exact (cl.1 z).trans (far _ (ok.inner x X z) m a b)
      · rw [←same]; exact (cl.2 y Y z at').trans (far y Y m a b)
    have step : ∀ x, S.X x → S.A x (v+1) = S.A x v ∨ S.A x (v+1) = S.A x v + 1 ∧ S.clear x v ∧ S.W x (v+1) = 132 := by
      intro x X
      by_cases w : S.Wr x v
      · obtain ⟨m,am,mv,near,⟨s1,s2,s3⟩,act⟩ := call x X w
        rcases act.age with h|⟨h1,h2,h3,h4,h5⟩
        · exact .inl (h.trans s1)
        refine .inr ⟨h1.trans (by rw [s1]),?_,h3⟩
        by_cases q : S.calm x m
        · exact over x X m am mv s1 (h5 q)
        obtain ⟨c,_,cw,cc⟩ := care x X
        have : c ≤ 8 := by
          rcases cc with z|⟨w,_,_,_,_,w1,w2,_⟩
          · omega
          · exact small ok w1 w2
        exact (cw (by omega)).resolve_right (by omega)
      · exact .inl (ok.rest x v X (by omega) (by omega) w).1
    have up : ∀ x, S.X x → S.A x v ≤ S.A x (v+1) := fun x X => by rcases step x X with h|h <;> omega
    refine ⟨fun u a b => ?_,fun x X => ?_,fun x X u a b => ?_⟩
    · rcases Nat.lt_or_ge v u with top|low
      · obtain rfl : u = v+1 := by omega
        intro x X z
        have I := ok.inner x X z
        have now := flat v (by omega) le_rfl x X z
        have s1 := step x X
        have s2 := step _ I
        constructor
        · rcases s1 with h|⟨h,cl,_⟩
          · have := up _ I; omega
          · have := cl.1 z; have := up _ I; omega
        · rcases s2 with h|⟨h,cl,_⟩
          · have := up x X; omega
          · have := cl.2 x X z rfl; have := up x X; omega
      · exact flat u a low
    · have clearUp : S.A x (v+1) = S.A x v → S.clear x v → S.clear x (v+1) := by
        intro same cl
        refine ⟨fun z => ?_,fun y Y z at' => ?_⟩
        · rw [same]; exact (cl.1 z).trans (up _ (ok.inner x X z))
        · rw [same]; exact (cl.2 y Y z at').trans (up y Y)
      by_cases w : S.Wr x v
      · obtain ⟨m,am,mv,near,⟨s1,s2,s3⟩,act⟩ := call x X w
        have r := ok.range x v X (by omega) (by omega)
        have cap' := ok.top x v X (by omega) (by omega)
        by_cases q : S.calm x m
        · refine ⟨0,by rw [act.timer q],fun h => ?_,.inl rfl⟩
          rcases step x X with same|⟨_,_,h'⟩
          · by_cases top : S.A x v = S.K
            · exact .inr (same.trans top)
            by_cases cl : S.clear x m
            · exact .inl (clearUp same (over x X m am mv s1 cl))
            exfalso
            rcases Nat.lt_or_ge 65 (S.W x m) with h65|h65
            · have := act.high h65; omega
            · have := (act.stuck q cl h65 (by omega)).1; omega
          · omega
        · obtain ⟨c,ct,cw,cc⟩ := care x X
          have win : p+S.h ≤ m → S.first (p+S.h) β (src x) ≤ m ∧ m < S.first (p+S.h) β (src x) + 4*S.h ∧
              S.first (p+S.h) β (src x) ≤ p+S.h+2*S.L*S.h := fun a =>
            window okv (base) stillv (fun u a b => flat u a (by omega)) X a mv q
          have late : p+S.h ≤ m := by
            by_contra! e
            apply q
            have eq : ∀ y, S.X y → S.B y m = β₀ := by
              intro y Y
              by_cases z : y = 0
              · rw [z]; exact base.old m am e
              · exact base.bits y m Y z am e.le
            exact ⟨fun z => (eq _ (ok.inner x X z)).trans (eq x X).symm,fun y Y _ _ => (eq y Y).trans (eq x X).symm⟩
          obtain ⟨f1,f2,f3⟩ := win late
          have r' := ok.pos
          refine ⟨c+1,?_,fun h => ?_,.inr ⟨v,lo,by omega,w,fun u a b => by omega,?_,by omega,f3⟩⟩
          · rcases act.drop with h|h <;> omega
          · by_cases top : S.A x v = S.K
            · exact .inr (by rcases step x X with same|⟨_,cl,_⟩
                             · exact same.trans top
                             · have := ok.top x (v+1) X (by omega) cap; omega)
            have : S.W x v + c ≤ 64 := by
              rcases Nat.lt_or_ge 65 (S.W x m) with h65|h65
              · have := act.high h65; omega
              rcases Nat.lt_or_ge 1 (S.W x m) with h1|h1
              · rcases act.low h1 h65 (by omega) with h'|h' <;> omega
              · rcases act.one (by omega) (by omega) with h'|h' <;> omega
            rcases step x X with same|⟨_,_,h'⟩
            · exact .inl (clearUp same ((cw this).resolve_right top))
            · omega
          · rcases cc with z|⟨w',w0,w1,w2,_,w4,w5,_⟩
            · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; omega
            · have g := ok.gap x w' v X (by omega) w1 (by omega) w2 w
              rcases Nat.eq_zero_or_pos c with z|pos
              · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; omega
              · obtain ⟨d,rfl⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
                simp only [Nat.add_sub_cancel] at w4 ⊢
                rw [Nat.add_mul]; omega
      · obtain ⟨q1,q2,q3,_⟩ := ok.rest x v X (by omega) (by omega) w
        obtain ⟨c,ct,cw,cc⟩ := care x X
        refine ⟨c,by rw [q3]; exact ct,fun h => ?_,?_⟩
        · rw [q2] at h
          rcases cw h with h'|h'
          · exact .inl (clearUp q1 h')
          · exact .inr (q1.trans h')
        · rcases cc with z|⟨w',w0,w1,w2,w3,rest⟩
          · exact .inl z
          refine .inr ⟨w',w0,by omega,w2,fun u a b => ?_,rest⟩
          rcases Nat.lt_or_ge u v with l|l
          · exact w3 u a l
          · obtain rfl : u = v := by omega
            exact w
    · rcases Nat.lt_or_ge u v with l|l
      · exact grow x X u a l
      · obtain rfl : u = v := by omega
        exact up x X

/-- After the wave: all bits are equal, and no cell has a call left which was spoiled. -/
theorem settled (h : p+S.h+(2*S.L+6)*S.h ≤ v) (cap : v ≤ n) (X : S.X x) :
    264 ≤ S.T x v ∧ (S.W x v ≤ 64 → S.clear x v ∨ S.A x v = S.K) := by
  have e : (2*S.L+6)*S.h = 2*S.L*S.h+6*S.h := by ring
  obtain ⟨c,ct,cw,cc⟩ := (hold ok base still v (by omega) cap).2.1 x X
  have zero : c = 0 := by
    rcases cc with z|⟨w,w0,w1,w2,w3,w4,w5,w6⟩
    · exact z
    obtain ⟨u,a,b,c⟩ := ok.busy x (w+1) X (by omega) (by omega)
    exact (w3 u (by omega) (by omega) c).elim
  subst zero
  exact ⟨by omega,fun h => cw (by omega)⟩

theorem calmLate (h : p+S.h+(2*S.L+4)*S.h ≤ m) (cap : m < n) (X : S.X x) : S.calm x m := by
  have e : (2*S.L+4)*S.h = 2*S.L*S.h+4*S.h := by ring
  by_contra no
  obtain ⟨_,b,c⟩ := window (ok.less cap.le) base (fun v a b => still v a (by omega))
    (fun u a b => (hold ok base still m (by omega) cap.le).1 u a b.le) X (by omega) le_rfl no
  omega
end
#print axioms hold

/-- The work which x has done, in calls. -/
def work (S : Row) (x : ℤ) (v : ℕ) : ℕ := 132*S.A x v + 66*x.natAbs + (132 - S.W x v)

/-- The date v is paid by the work, up to the constants E and C. -/
def Paid (S : Row) (p E C : ℕ) (x : ℤ) (v : ℕ) : Prop :=
  S.A x v < S.K → ∃ w, p ≤ w ∧ w ≤ v ∧ (∀ u, w ≤ u → u < v → ¬S.Wr x u) ∧ w + E ≤ C + S.work x v*S.h

theorem Paid.more {E C C' : ℕ} (h : S.Paid p E C x v) (le : C ≤ C') : S.Paid p E C' x v := fun a => by
  obtain ⟨w,x,y,z,k⟩ := h a
  exact ⟨w,x,y,z,by omega⟩

theorem Paid.date {E C : ℕ} (ok : S.Ok p n) (X : S.X x) (cap : v ≤ n) (h : S.Paid p E C x v) (a : S.A x v < S.K) :
    v + E < C + (S.work x v+1)*S.h := by
  obtain ⟨w,w0,w1,w2,k⟩ := h a
  have : v < w+S.h := by
    by_contra! late
    obtain ⟨u,a,b,c⟩ := ok.busy x w X w0 (by omega)
    exact w2 u a (by omega) c
  rw [Nat.add_mul]; omega

section
variable {E C : ℕ} (ok : S.Ok p n)
include ok

/-- One quiet call keeps the account. -/
theorem paidStep (lo : p+S.h ≤ v) (cap : v < n) (flat : ∀ u, p ≤ u → u ≤ v → S.lay u) (calm : ∀ x, S.X x → ∀ m, v+1 ≤ m+S.h → m ≤ v → S.calm x m)
    (paid : ∀ u, v+1 ≤ u+S.h → u ≤ v → ∀ x, S.X x → S.Paid p E C x u) (X : S.X x) : S.Paid p E C x (v+1) := by
  intro young
  have pos := ok.pos
  have r := ok.range x v X (by omega) (by omega)
  by_cases w : S.Wr x v
  · obtain ⟨m,am,mv,near,same,act⟩ := ok.call x v X lo cap w
    have act := act (flat m am mv)
    obtain ⟨s1,s2,_,_⟩ := same m le_rfl mv
    have q := calm x X m near mv
    refine ⟨v+1,by omega,le_rfl,fun u a b => by omega,?_⟩
    have old : S.A x v < S.K := by rcases act.age with h|h <;> omega
    have done : S.work x (v+1) = S.work x v + 1 → v+1+E ≤ C + S.work x (v+1)*S.h := by
      intro h
      have := (paid v (by omega) le_rfl x X).date ok X cap.le old
      rw [h]; omega
    rcases Nat.lt_or_ge 65 (S.W x m) with h65|h65
    · apply done
      have a := act.high h65
      have b : S.A x (v+1) = S.A x m := by
        rcases act.age with h|h
        · exact h
        · omega
      unfold work; omega
    by_cases cl : S.clear x m
    · apply done
      rcases Nat.lt_or_ge 1 (S.W x m) with h1|h1
      · have b : S.A x (v+1) = S.A x m := by
          rcases act.age with h|h
          · exact h
          · omega
        rcases act.low h1 h65 (by omega) with h'|h'
        · unfold work; omega
        · exact (h'.2 ⟨q,cl⟩).elim
      · have a := act.fire (by omega) (by omega) q cl
        have b : S.W x (v+1) = 132 := by
          rcases act.one (by omega) (by omega) with h'|h' <;> omega
        unfold work; omega
    obtain ⟨w1,a1⟩ := act.stuck q cl h65 (by omega)
    -- the cell which holds x back
    obtain ⟨y,Y,ay,wy⟩ : ∃ y, S.X y ∧ S.A y m < S.K ∧ S.work y m + 2 ≤ S.work x (v+1) := by
      have fl := flat m am mv
      unfold clear at cl
      rw [not_and_or] at cl
      rcases cl with h|h
      · push Not at h
        obtain ⟨z,less⟩ := h
        have I := ok.inner x X z
        have := fl x X z
        have := inr_abs z
        have := ok.range _ m I am (by omega)
        exact ⟨_,I,by omega,by unfold work; omega⟩
      · push Not at h
        obtain ⟨y,Y,z,at',less⟩ := h
        have := inr_abs z
        rw [at'] at this
        have := fl y Y z
        rw [at'] at this
        have := ok.range _ m Y am (by omega)
        exact ⟨y,Y,by omega,by unfold work; omega⟩
    have d := (paid m near mv y Y).date ok Y (by omega) ay
    have : (S.work y m+2)*S.h ≤ S.work x (v+1)*S.h := Nat.mul_le_mul_right _ wy
    rw [Nat.add_mul] at d this
    omega
  · obtain ⟨q1,q2,_,_⟩ := ok.rest x v X (by omega) (by omega) w
    obtain ⟨w',w0,w1,w2,k⟩ := paid v (by omega) le_rfl x X (by omega)
    refine ⟨w',w0,by omega,fun u a b => ?_,by unfold work at k ⊢; rw [q1,q2]; exact k⟩
    rcases Nat.lt_or_ge u v with l|l
    · exact w2 u a l
    · obtain rfl : u = v := by omega
      exact w

/-- One toss costs a few widths. -/
theorem paidOn (base : S.Base p β β₀) (still : ∀ v, p+S.h ≤ v → v < n → S.B 0 v = β) (paid : ∀ x, S.X x → S.Paid p E C x (p+S.h)) :
    ∀ v, p+S.h ≤ v → v ≤ n → ∀ x, S.X x → S.Paid p E (C+(2*S.L+140)*S.h) x v := by
  have pos := ok.pos
  have grow : ∀ x, S.X x → ∀ v, p+S.h ≤ v → v ≤ n → S.A x (p+S.h) ≤ S.A x v := by
    intro x X v lo
    induction v,lo using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ v lo ih => exact fun h => (ih (by omega)).trans ((hold ok base still n (by omega) le_rfl).2.2 x X v (by omega) (by omega))
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro lo cap x X
    rcases Nat.lt_or_ge (p+S.h+(2*S.L+6)*S.h) v with late|early
    · obtain ⟨u,rfl⟩ : ∃ u, v = u+1 := ⟨v-1,by omega⟩
      have e : (2*S.L+6)*S.h = (2*S.L+4)*S.h+2*S.h := by ring
      refine paidStep ok (by omega) (by omega) (hold ok base still u (by omega) (by omega)).1
        (fun x X m a b => calmLate ok base still (by omega) (by omega) X) (fun w a b x X => ih w (by omega) (by omega) (by omega) x X) X
    intro young
    have g := grow x X v lo cap
    have d := (paid x X).date ok X (by omega) (by omega)
    refine ⟨v,by omega,le_rfl,fun u a b => by omega,?_⟩
    have r1 := ok.range x v X (by omega) cap
    have : S.work x (p+S.h) ≤ S.work x v + 132 := by unfold work; omega
    have : (S.work x (p+S.h)+1)*S.h ≤ (S.work x v+133)*S.h := Nat.mul_le_mul_right _ (by omega)
    have e1 : (S.work x v+133)*S.h = S.work x v*S.h+133*S.h := by ring
    have e2 : (2*S.L+140)*S.h = (2*S.L+6)*S.h+134*S.h := by ring
    omega
end

/-- The center does not toss again soon after s. -/
def Gate (S : Row) (D s : ℕ) : Prop :=
  ∀ g, S.G g → S.A 0 s ≤ g → S.A 0 s = g ∧ S.W 0 s ≤ 128 ∨ S.A 0 s + D ≤ g

theorem rare {D : ℕ} (ok : S.Ok p n) (base : S.Base p β β₀) (still : ∀ v, p+S.h ≤ v → v < n → S.B 0 v = β) (O : S.X 0)
    (gate : S.Gate D (p+S.h)) (deep : S.L + 20 ≤ D) (lo : p+S.h ≤ v) (cap : v < n) (_w : S.Wr 0 v)
    (new : S.W 0 v = 129) (at' : S.G (S.A 0 v)) :
    p+S.h+(2*S.L+8)*S.h ≤ v ∧ S.A 0 (p+S.h) + D ≤ S.A 0 v := by
  have pos := ok.pos
  have grow : ∀ u, p+S.h ≤ u → u ≤ n → S.A 0 (p+S.h) ≤ S.A 0 u := by
    intro v lo
    induction v,lo using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ v lo ih => exact fun h => (ih (by omega)).trans ((hold ok base still n (by omega) le_rfl).2.2 0 O v (by omega) (by omega))
  -- the work and the wait of the center since s
  have run : ∀ u, p+S.h ≤ u → u ≤ v →
      (S.A 0 (p+S.h) = S.A 0 u → S.W 0 (p+S.h) ≤ 128 → S.W 0 u ≤ 128) ∧
      ∃ k, 132*S.A 0 u + (132-S.W 0 u) ≤ 132*S.A 0 (p+S.h) + (132-S.W 0 (p+S.h)) + k ∧
        (k = 0 ∨ ∃ w, p+S.h ≤ w ∧ w < u ∧ S.Wr 0 w ∧ p+S.h+(k-1)*S.lo ≤ w) := by
    intro u lo
    induction u,lo using Nat.le_induction with
    | base => exact fun _ => ⟨fun _ h => h,0,le_rfl,.inl rfl⟩
    | succ u lo ih =>
      intro hi
      obtain ⟨one,k,bill,last⟩ := ih (by omega)
      have g1 := grow u lo (by omega)
      by_cases w : S.Wr 0 u
      · obtain ⟨m,am,mv,near,same,act⟩ := ok.call 0 u O lo (by omega) w
        have act := act ((hold ok base still u lo (by omega)).1 m am mv)
        obtain ⟨s1,s2,_,_⟩ := same m le_rfl mv
        have r := ok.range 0 u O (by omega) (by omega)
        have move : S.A 0 (u+1) = S.A 0 u ∧ (S.W 0 u ≤ S.W 0 (u+1) + 1 ∧ S.W 0 (u+1) ≤ max 65 (S.W 0 u)) ∨
            S.A 0 (u+1) = S.A 0 u + 1 ∧ S.W 0 u = 1 ∧ S.W 0 (u+1) = 132 := by
          rcases act.age with h|⟨h1,h2,h3,_⟩
          · refine .inl ⟨h.trans s1,?_⟩
            have t := ok.top 0 u O (by omega) (by omega)
            rcases Nat.lt_or_ge 65 (S.W 0 m) with h65|h65
            · have := act.high h65; omega
            by_cases top : S.A 0 m = S.K
            · have := act.still top
              have := act.slow
              omega
            rcases Nat.lt_or_ge 1 (S.W 0 m) with h1|h1
            · rcases act.low h1 h65 (by omega) with h'|h' <;> omega
            · rcases act.one (by omega) (by omega) with h'|h' <;> omega
          · exact .inr ⟨by omega,by omega,h3⟩
        refine ⟨fun e l => ?_,k+1,by clear last; omega,.inr ⟨u,lo,by omega,w,?_⟩⟩
        · rcases move with ⟨a,_,b⟩|⟨a,_⟩
          · have := one (by omega) l; omega
          · omega
        · rcases last with z|⟨w',w0,w1,w2,w3⟩
          · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; exact lo
          · have g := ok.gap 0 w' u O (by omega) w1 (by omega) w2 w
            rcases Nat.eq_zero_or_pos k with z|pos
            · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; exact lo
            · obtain ⟨d,rfl⟩ : ∃ d, k = d+1 := ⟨k-1,by omega⟩
              simp only [Nat.add_sub_cancel] at w3 ⊢
              rw [Nat.add_mul]; omega
      · obtain ⟨q1,q2,_,_⟩ := ok.rest 0 u O (by omega) (by omega) w
        rw [q1,q2]
        refine ⟨one,k,bill,?_⟩
        rcases last with z|⟨w',w0,w1,w2,w3⟩
        · exact .inl z
        · exact .inr ⟨w',w0,by omega,w2,w3⟩
  obtain ⟨one,k,bill,last⟩ := run v lo le_rfl
  have far : S.A 0 (p+S.h) + D ≤ S.A 0 v := by
    rcases gate _ at' (grow v lo cap.le) with ⟨a,b⟩|h
    · have := one a b; omega
    · exact h
  refine ⟨?_,far⟩
  rw [new] at bill
  have many : 100*D ≤ k-1 := by clear last; omega
  rcases last with z|⟨w',w0,w1,_,w3⟩
  · omega
  have a : (100*D)*S.lo ≤ (k-1)*S.lo := Nat.mul_le_mul_right _ many
  have b : (100*(S.L+20))*S.lo ≤ (100*D)*S.lo := Nat.mul_le_mul_right _ (by omega)
  have c : (2*S.L+8)*(2*S.h) ≤ (2*S.L+8)*(3*S.lo) := Nat.mul_le_mul_left _ ok.ratio
  have d : (2*S.L+8)*(3*S.lo) ≤ (100*(S.L+20))*S.lo := by
    calc _ = (6*S.L+24)*S.lo := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have e : (2*S.L+8)*(2*S.h) = 2*((2*S.L+8)*S.h) := by ring
  omega

/-- The row at the date v, in the interval after its last toss. j counts the tosses. -/
structure Now (S : Row) (p₀ E C D₂ : ℕ) (v : ℕ) (p : ℕ) (β β₀ : Bool) (j : ℕ) : Prop where
  from₀ : p₀ ≤ p
  here : p+S.h ≤ v
  base : S.Base p β β₀
  still : ∀ u, p+S.h ≤ u → u ≤ v → S.B 0 u = β
  gate : S.Gate (S.L+20) (p+S.h)
  paid : ∀ x, S.X x → S.Paid p E (C+j*((2*S.L+140)*S.h)) x (p+S.h)
  count : j = 0 ∨ S.A 0 (p₀+S.h) + (j-1)*D₂ ≤ S.A 0 (p+S.h) ∧ S.G (S.A 0 (p+S.h))
  flat : ∀ u, p₀ ≤ u → u ≤ v → S.lay u
  grow : S.A 0 (p₀+S.h) ≤ S.A 0 (p+S.h)
  first : j = 0 → p = p₀

theorem Paid.shift {E C p' : ℕ} (ok : S.Ok p n) (X : S.X x) (_le : p ≤ p') (at' : p'+S.h ≤ v) (cap : v ≤ n) (h : S.Paid p E C x v) :
    S.Paid p' E C x v := by
  intro a
  obtain ⟨w,w0,w1,w2,k⟩ := h a
  refine ⟨w,?_,w1,w2,k⟩
  by_contra! early
  obtain ⟨u,a,b,c⟩ := ok.busy x w X w0 (by omega)
  exact w2 u a (by omega) c

theorem Ok.later {p' : ℕ} (ok : S.Ok p n) (h : p ≤ p') : S.Ok p' n where
  pos := ok.pos
  ratio := ok.ratio
  inner := ok.inner
  bound := ok.bound
  rest := fun x w a b c => ok.rest x w a (by omega) c
  call := fun x w a b c d => by
    obtain ⟨m,q0,q1,q2,q3⟩ := ok.call x w a (by omega) c d
    exact ⟨m,by omega,q1,q2,q3⟩
  gap := fun x u w a b c d => ok.gap x u w a (by omega) c d
  busy := fun x u a b c => ok.busy x u a (by omega) c
  range := fun x w a b c => ok.range x w a (by omega) c
  top := fun x w a b c => ok.top x w a (by omega) c

theorem always {E C D₂ : ℕ} (ok : S.Ok p n) (O : S.X 0) (base : S.Base p β β₀) (gate : S.Gate (S.L+20) (p+S.h))
    (wide : ∀ g g', S.G g → S.G g' → g < g' → g+D₂ ≤ g') (D : S.L+20 ≤ D₂) (paid : ∀ x, S.X x → S.Paid p E C x (p+S.h)) :
    ∀ v, p+S.h ≤ v → v ≤ n → ∃ p' β β₀ j, S.Now p E C D₂ v p' β β₀ j := by
  intro v lo
  induction v,lo using Nat.le_induction with
  | base =>
    intro _
    refine ⟨p,β,β₀,0,le_rfl,le_rfl,base,fun u a b => ?_,gate,fun x X => (paid x X).more (by omega),.inl rfl,base.lay,le_rfl,fun _ => rfl⟩
    obtain rfl : u = p+S.h := by omega
    exact base.new
  | succ v lo ih =>
    intro cap
    obtain ⟨p',β,β₀,j,N⟩ := ih (by omega)
    have okp := ok.later N.from₀
    have ok1 := okp.less cap
    have still : ∀ u, p'+S.h ≤ u → u < v+1 → S.B 0 u = β := fun u a b => N.still u a (by omega)
    have H := hold ok1 N.base still (v+1) (by have := N.here; omega) le_rfl
    have here := N.here
    have pos := ok.pos
    have flat : ∀ u, p ≤ u → u ≤ v+1 → S.lay u := by
      intro u a b
      rcases Nat.lt_or_ge v u with h|h
      · exact H.1 u (by omega) b
      · exact N.flat u a h
    by_cases same : S.B 0 (v+1) = β
    · refine ⟨p',β,β₀,j,N.from₀,by omega,N.base,fun u a b => ?_,N.gate,N.paid,N.count,flat,N.grow,N.first⟩
      rcases Nat.lt_or_ge v u with h|h
      · obtain rfl : u = v+1 := by omega
        exact same
      · exact N.still u a h
    have now := N.still v here le_rfl
    have w : S.Wr 0 v := by
      by_contra no
      exact same ((ok1.rest 0 v O (by omega) (by omega) no).2.2.2.trans now)
    obtain ⟨m,am,mv,near,sm,act⟩ := ok1.call 0 v O here (by omega) w
    have act := act (H.1 m am (by omega))
    obtain ⟨s1,s2,_,s4⟩ := sm m le_rfl mv
    obtain ⟨t1,t2⟩ := (act.toss rfl).resolve_left fun h => same (h.trans (s4.trans now))
    rw [s2] at t1
    rw [s1] at t2
    obtain ⟨late,far⟩ := rare ok1 N.base still O N.gate le_rfl here (by omega) w t1 t2
    have e : (2*S.L+8)*S.h = 2*S.L*S.h+8*S.h := by ring
    have e6 : (2*S.L+6)*S.h = 2*S.L*S.h+6*S.h := by ring
    obtain ⟨q,hq⟩ : ∃ q, q+S.h = v+1 := ⟨v+1-S.h,by omega⟩
    have okv := ok1.less (Nat.le_succ v)
    have stillv : ∀ u, p'+S.h ≤ u → u ≤ v → S.B 0 u = β := N.still
    have flatv : ∀ u, p' ≤ u → u < v → S.lay u := fun u a b => H.1 u a (by omega)
    have bits : ∀ x u, S.X x → q ≤ u → u ≤ v → S.B x u = β := fun x u X a b =>
      quietBits okv N.base stillv flatv X (by omega) b
    have next : S.A 0 (v+1) = S.A 0 v ∧ S.W 0 (v+1) = 128 := by
      have := act.high (by omega)
      rcases act.age with h|h <;> omega
    have jump : j = 0 ∨ S.A 0 (p'+S.h) + D₂ ≤ S.A 0 v := N.count.imp id fun h => wide _ _ h.2 t2 (by omega)
    refine ⟨q,S.B 0 (v+1),β,j+1,by omega,by omega,⟨fun u a b => H.1 u (by omega) (by omega),fun x u X z a b => ?_,
      fun u a b => bits 0 u O a (by omega),by rw [hq],fun x u X a b => H.2.2 x X u (by omega) (by omega),fun x X => ?_⟩,
      fun u a b => ?_,?_,fun x X => ?_,.inr ⟨?_,?_⟩,flat,?_,fun h => absurd h (Nat.succ_ne_zero j)⟩
    · rcases Nat.lt_or_ge v u with h|h
      · obtain rfl : u = v+1 := by omega
        by_cases w : S.Wr x v
        · obtain ⟨m,am,mv,near,_,act⟩ := ok1.call x v X here (by omega) w
          rw [(act (H.1 m am (by omega))).bit z]
          exact bits _ m (ok.inner x X z) (by omega) mv
        · rw [(ok1.rest x v X (by omega) (by omega) w).2.2.2]
          exact bits x v X (by omega) le_rfl
      · exact bits x u X a h
    · rw [hq]
      exact settled ok1 N.base still (by omega) le_rfl X
    · obtain rfl : u = v+1 := by omega
      rfl
    · rw [hq]
      intro g G le
      rw [next.1] at le ⊢
      rcases le.eq_or_lt with e|less
      · exact .inl ⟨e,by omega⟩
      · exact .inr (by have := wide _ _ t2 G less; omega)
    · have e : C + (j+1)*((2*S.L+140)*S.h) = C + j*((2*S.L+140)*S.h) + (2*S.L+140)*S.h := by ring
      rw [e,hq]
      exact (paidOn ok1 N.base still N.paid (v+1) (by omega) le_rfl x X).shift ok1 X (by omega) (by omega) le_rfl
    · rw [hq,next.1]
      rcases N.count with z|⟨c1,_⟩
      · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; have := N.grow; omega
      · rcases Nat.eq_zero_or_pos j with z|pos'
        · subst z; simp only [Nat.zero_add,Nat.sub_self,Nat.zero_mul,Nat.add_zero]; have := N.grow; omega
        · obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
          have := jump.resolve_left (by omega)
          simp only [Nat.add_sub_cancel] at c1 ⊢
          rw [Nat.add_mul]; omega
    · rw [hq,next.1]; exact t2
    · rw [hq,next.1]; have := N.grow; omega
#print axioms always

/-- What the row gives at each date. -/
theorem row {E C D₂ : ℕ} (ok : S.Ok p n) (O : S.X 0) (base : S.Base p β β₀) (gate : S.Gate (S.L+20) (p+S.h))
    (wide : ∀ g g', S.G g → S.G g' → g < g' → g+D₂ ≤ g') (D : S.L+20 ≤ D₂) (paid : ∀ x, S.X x → S.Paid p E C x (p+S.h))
    (lo : p+S.h ≤ v) (cap : v ≤ n) :
    S.lay v ∧ ∀ x, S.X x → 256 ≤ S.T x v ∧ (S.A x v < S.K → ∃ j, (j-1)*D₂ ≤ S.K ∧
      v + E < C + (j+1)*((2*S.L+140)*S.h) + (S.work x v+1)*S.h) := by
  obtain ⟨p',β,β₀,j,N⟩ := always ok O base gate wide D paid v lo cap
  have here := N.here
  have okv := (ok.later N.from₀).less cap
  have still : ∀ u, p'+S.h ≤ u → u < v → S.B 0 u = β := fun u a b => N.still u a b.le
  refine ⟨N.flat v (by omega) le_rfl,fun x X => ⟨?_,fun young => ⟨j,?_,?_⟩⟩⟩
  · obtain ⟨c,ct,_,cc⟩ := (hold okv N.base still v here le_rfl).2.1 x X
    have : c ≤ 8 := by
      rcases cc with z|⟨w,_,_,_,_,w1,w2,_⟩
      · omega
      · exact small okv w1 w2
    omega
  · have := ok.top 0 (p'+S.h) O (by have := N.from₀; omega) (by omega)
    rcases N.count with z|⟨h,_⟩
    · subst z; simp
    · omega
  · have := (paidOn okv N.base still N.paid v here le_rfl x X).date okv X le_rfl young
    have e : C + (j+1)*((2*S.L+140)*S.h) = C + j*((2*S.L+140)*S.h) + (2*S.L+140)*S.h := by ring
    rw [e]; exact this
#print axioms row

/-- The age rises by at most one with each call. -/
theorem climb (ok : S.Ok p n) (flat : ∀ u, p ≤ u → u ≤ n → S.lay u) (X : S.X x) (a : p+S.h ≤ u) :
    ∀ v, u ≤ v → v ≤ n → ∃ k, S.A x v ≤ S.A x u + k ∧ (k = 0 ∨ ∃ w, u ≤ w ∧ w < v ∧ S.Wr x w ∧ u + (k-1)*S.lo ≤ w) := by
  intro v lo
  induction v,lo using Nat.le_induction with
  | base => exact fun _ => ⟨0,le_rfl,.inl rfl⟩
  | succ v lo ih =>
    intro cap
    obtain ⟨k,h1,h2⟩ := ih (by omega)
    by_cases w : S.Wr x v
    · obtain ⟨m,am,mv,_,same,act⟩ := ok.call x v X (by omega) (by omega) w
      have := (same m le_rfl mv).1
      refine ⟨k+1,?_,.inr ⟨v,lo,by omega,w,?_⟩⟩
      · rcases (act (flat m am (by omega))).age with h|h <;> omega
      · rcases h2 with z|⟨q,q1,q2,q3,q4⟩
        · subst z; simpa using lo
        · have := ok.gap x q v X (by omega) q2 (by omega) q3 w
          rcases Nat.eq_zero_or_pos k with z|z
          · subst z; simpa using lo
          · obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
            simp only [Nat.add_sub_cancel] at q4 ⊢
            rw [Nat.add_mul]; omega
    · refine ⟨k,(ok.rest x v X (by omega) (by omega) w).1.le.trans h1,h2.imp id ?_⟩
      rintro ⟨q,a,b,c⟩
      exact ⟨q,a,by omega,c⟩

/-- Ages do not fall. -/
theorem upward (ok : S.Ok p n) (flat : ∀ u, p ≤ u → u ≤ n → S.lay u) (X : S.X x) (a : p+S.h ≤ u) :
    ∀ v, u ≤ v → v ≤ n → S.A x u ≤ S.A x v := by
  intro v lo
  induction v,lo using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ v lo ih =>
    intro cap
    have h1 := ih (by omega)
    by_cases w : S.Wr x v
    · obtain ⟨m,am,mv,_,same,act⟩ := ok.call x v X (by omega) (by omega) w
      have := (same m le_rfl mv).1
      rcases (act (flat m am (by omega))).age with h|h <;> omega
    · exact h1.trans (ok.rest x v X (by omega) (by omega) w).1.ge

/-- When no toss was due in the last ages all bits are equal. -/
theorem calmEnd {E C D₂ : ℕ} (ok : S.Ok p n) (O : S.X 0) (base : S.Base p β β₀) (gate : S.Gate (S.L+20) (p+S.h))
    (wide : ∀ g g', S.G g → S.G g' → g < g' → g+D₂ ≤ g') (D : S.L+20 ≤ D₂) (paid : ∀ x, S.X x → S.Paid p E C x (p+S.h))
    (lo : p+S.h ≤ n) (young : S.A 0 (p+S.h) + (3*S.L+4) ≤ S.A 0 n) (none : ∀ g, S.G g → g ≤ S.A 0 n → g + (3*S.L+4) ≤ S.A 0 n) :
    ∃ b, ∀ v, p+S.h ≤ v → n ≤ v+S.h → v ≤ n → ∀ x, S.X x → S.B x v = b := by
  obtain ⟨p',β,β₀,j,N⟩ := always ok O base gate wide D paid n lo le_rfl
  have here := N.here
  have from₀ := N.from₀
  have okv := ok.later N.from₀
  obtain ⟨k,k1,k2⟩ := climb ok N.flat O (by omega : p+S.h ≤ p'+S.h) n here le_rfl
  have far : S.A 0 (p'+S.h) + (3*S.L+4) ≤ S.A 0 n := by
    rcases Nat.eq_zero_or_pos j with z|z
    · rw [N.first z]; exact young
    · exact none _ (N.count.resolve_left (by omega)).2 (upward ok N.flat O (by omega) n here le_rfl)
  have many : 3*S.L+4 ≤ k := by omega
  obtain ⟨w,w1,w2,_,w4⟩ := k2.resolve_left (by omega)
  have ratio := ok.ratio
  have : (3*S.L+3)*S.lo ≤ (k-1)*S.lo := Nat.mul_le_mul_right _ (by omega)
  have e : 2*((3*S.L+3)*S.lo) = (2*S.L)*(3*S.lo)+6*S.lo := by ring
  have e' : (2*S.L)*(2*S.h) ≤ (2*S.L)*(3*S.lo) := Nat.mul_le_mul_left _ ratio
  have e2 : (2*S.L)*(2*S.h) = 2*(2*S.L*S.h) := by ring
  refine ⟨β,fun v _ v1 v2 x X => quietBits okv N.base N.still (fun u a b => N.flat u (by omega) b.le) X (by omega) v2⟩
#print axioms calmEnd

/-- At the last age but one a cell off the center waits with 2. -/
theorem waits (ok : S.Ok p n) (flat : ∀ u, p ≤ u → u ≤ n → S.lay u) (young : ∀ x, S.X x → S.A x (p+S.h) < S.K) (X : S.X x) :
    ∀ v, p+S.h ≤ v → v ≤ n → S.A x v = S.K → (x ≠ 0 → 2 ≤ S.W x v) ∧ (S.W x v ≤ 2 → S.ready x v) := by
  have pos := ok.pos
  -- one call back
  have back : ∀ v, p+S.h ≤ v → v < n → ∀ x, S.X x → S.A x (v+1) = S.K → S.A x v = S.K ∧ (S.W x (v+1) = S.W x v ∨
      ∃ m, p ≤ m ∧ m ≤ v ∧ S.W x m = S.W x v ∧ S.A x m = S.K ∧ S.Act x m (v+1) ∧ ∀ w, m ≤ w → w ≤ v → S.A x w = S.A x v) ∨ S.W x (v+1) = 132 := by
    intro v a b x X top
    by_cases w : S.Wr x v
    · obtain ⟨m,am,mv,near,same,act⟩ := ok.call x v X a b w
      have act := act (flat m am (by omega))
      obtain ⟨s1,s2,_,_⟩ := same m le_rfl mv
      rcases act.age with h|h
      · exact .inl ⟨by omega,.inr ⟨m,am,mv,s2,by omega,act,fun w a b => (same w a b).1⟩⟩
      · exact .inr h.2.2.1
    · obtain ⟨q1,q2,_,_⟩ := ok.rest x v X (by omega) b w
      exact .inl ⟨by omega,.inl q2⟩
  have first : ∀ v, p+S.h ≤ v → v ≤ n → ∀ x, S.X x → x ≠ 0 → S.A x v = S.K → 2 ≤ S.W x v := by
    intro v lo
    induction v,lo using Nat.le_induction with
    | base => intro _ x X _ h; have := young x X; omega
    | succ v lo ih =>
      intro cap x X z top
      rcases back v lo (by omega) x X top with ⟨old,same|⟨m,am,mv,s,at',act,line⟩⟩|h
      · rw [same]; exact ih (by omega) x X z old
      · have := ih (by omega) x X z old
        rcases Nat.lt_or_ge 2 (S.W x m) with g|g
        · have := act.slow; omega
        · exact (((act.peak at').2.2 (by omega)).1 z).ge
      · omega
  have hold2 : ∀ v, p+S.h ≤ v → v < n → ∀ x, S.X x → x ≠ 0 → S.A x v = S.K → S.W x v = 2 → S.A x (v+1) = S.K ∧ S.W x (v+1) = 2 := by
    intro v a b x X z top wait
    by_cases w : S.Wr x v
    · obtain ⟨m,am,mv,near,same,act⟩ := ok.call x v X a b w
      have act := act (flat m am (by omega))
      obtain ⟨s1,s2,_,_⟩ := same m le_rfl mv
      refine ⟨?_,((act.peak (by omega)).2.2 (by omega)).1 z⟩
      rcases act.age with h|h <;> omega
    · obtain ⟨q1,q2,_,_⟩ := ok.rest x v X (by omega) b w
      exact ⟨by omega,by omega⟩
  have carry : ∀ x m v, S.ready x m → p+S.h ≤ m → m ≤ v → v ≤ n → S.ready x v := by
    intro x m v r a b c y Y z at'
    have : ∀ k, m+k ≤ v → S.A y (m+k) = S.K ∧ S.W y (m+k) = 2 := by
      intro k
      induction k with
      | zero => exact fun _ => r y Y z at'
      | succ k ih => intro h; obtain ⟨i,j⟩ := ih (by omega); exact hold2 (m+k) (by omega) (by omega) y Y z i j
    have := this (v-m) (by omega)
    rwa [show m+(v-m) = v by omega] at this
  intro v lo cap top
  refine ⟨fun z => first v lo cap x X z top,?_⟩
  revert cap top
  induction v,lo using Nat.le_induction with
  | base => intro _ h; have := young x X; omega
  | succ v lo ih =>
    intro cap top low
    rcases back v lo (by omega) x X top with ⟨old,same|⟨m,am,mv,s,at',act,line⟩⟩|h
    · exact carry x v (v+1) (ih (by omega) old (by omega)) lo (by omega) cap
    · rcases Nat.lt_or_ge 2 (S.W x m) with g|g
      · have := act.slow
        rcases (act.peak at').2.1 (by omega) with h|h
        · by_cases late : p+S.h ≤ m
          · exact carry x m (v+1) h.2 late (by omega) cap
          · exfalso
            have := line (p+S.h) (by omega) lo; have := young x X; omega
        · omega
      · exact carry x v (v+1) (ih (by omega) old (by omega)) lo (by omega) cap
    · omega
#print axioms waits

theorem summit {q : ℕ} (ok : S.Ok p n) (O : S.X 0) (flat : ∀ u, p ≤ u → u ≤ n → S.lay u)
    (two : ∀ x, S.X x → x ≠ 0 → ∀ v, q ≤ v → v ≤ n → 2 ≤ S.W x v)
    (from₀ : p+S.h ≤ q) (all : ∀ x, S.X x → ∀ v, q ≤ v → v ≤ n → S.A x v = S.K) (room : q+(2*S.L+140)*S.h ≤ n) :
    ∃ v, q ≤ v ∧ v ≤ n ∧ S.W 0 v = 1 := by
  have pos := ok.pos
  have call : ∀ x v, S.X x → q+S.h ≤ v → v < n → S.Wr x v → ∃ m, v+1 ≤ m+S.h ∧ m ≤ v ∧ S.W x m = S.W x v ∧ S.Act x m (v+1) := by
    intro x v X a b w
    obtain ⟨m,am,mv,near,same,act⟩ := ok.call x v X (by omega) b w
    exact ⟨m,near,mv,(same m le_rfl mv).2.1,act (flat m am (by omega))⟩
  have down : ∀ x, S.X x → ∀ k u, q+S.h ≤ u → u+k ≤ n → S.W x (u+k) ≤ S.W x u := by
    intro x X k u a
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro h
      refine le_trans ?_ (ih (by omega))
      by_cases w : S.Wr x (u+k)
      · obtain ⟨m,m1,m2,s,act⟩ := call x (u+k) X (by omega) (by omega) w
        rw [←s]; exact act.still (all x X m (by omega) (by omega))
      · exact (ok.rest x (u+k) X (by omega) (by omega) w).2.1.le
  have mono : ∀ x, S.X x → ∀ u v, q+S.h ≤ u → u ≤ v → v ≤ n → S.W x v ≤ S.W x u := by
    intro x X u v a b c
    have := down x X (v-u) u a (by omega)
    rwa [show u+(v-u) = v by omega] at this
  have count : ∀ x, S.X x → ∀ k, q+S.h+k*S.h ≤ n → S.W x (q+S.h+k*S.h) + k ≤ 132 ∨ S.W x (q+S.h+k*S.h) ≤ 3 := by
    intro x X k
    induction k with
    | zero => intro h; left; have := (ok.range x (q+S.h+0*S.h) X (by omega) h).2; omega
    | succ k ih =>
      intro h
      have e : q+S.h+(k+1)*S.h = q+S.h+k*S.h+S.h := by ring
      rw [e] at h ⊢
      obtain ⟨v,v1,v2,w⟩ := ok.busy x (q+S.h+k*S.h) X (by omega) h
      obtain ⟨m,m1,m2,s,act⟩ := call x v X (by omega) (by omega) w
      have a := mono x X (v+1) (q+S.h+k*S.h+S.h) (by omega) (by omega) h
      have b := mono x X (q+S.h+k*S.h) v (by omega) v1 (by omega)
      have pk := act.peak (all x X m (by omega) (by omega))
      rcases ih (by omega) with i|i
      · rcases Nat.lt_or_ge 3 (S.W x m) with g|g
        · have := pk.1 g; omega
        · right; have := act.still (all x X m (by omega) (by omega)); omega
      · right; have := act.still (all x X m (by omega) (by omega)); omega
  have three : ∀ x, S.X x → ∀ v, q+131*S.h ≤ v → v ≤ n → S.W x v ≤ 3 := by
    intro x X v a b
    have e : q+S.h+130*S.h = q+131*S.h := by ring
    have := count x X 130 (by omega)
    rw [e] at this
    have := mono x X _ v (by omega) a b
    omega
  have sweep : ∀ i x, S.X x → S.L+1 ≤ x.natAbs+i → ∀ v, q+131*S.h+2*i*S.h ≤ v → v ≤ n → S.W x v ≤ 2 := by
    intro i
    induction i with
    | zero => intro x X h; have := ok.bound x X; omega
    | succ i ih =>
      intro x X h v a b
      have e : 2*(i+1)*S.h = 2*i*S.h+2*S.h := by ring
      rw [e] at a
      obtain ⟨u,u1,u2,w⟩ := ok.busy x (q+131*S.h+2*i*S.h+S.h) X (by omega) (by omega)
      obtain ⟨m,m1,m2,s,act⟩ := call x u X (by omega) (by omega) w
      refine (mono x X (u+1) v (by omega) (by omega) b).trans ?_
      have pk := act.peak (all x X m (by omega) (by omega))
      have t := three x X m (by omega) (by omega)
      rcases t.eq_or_lt with h3|h3
      · refine ((pk.2.1 h3).resolve_right fun z => z.2 fun y Y z at' => ⟨all y Y m (by omega) (by omega),?_⟩).1.le
        have := inr_abs z
        rw [at'] at this
        exact le_antisymm (ih y Y (by omega) m (by omega) (by omega)) (two y Y z m (by omega) (by omega))
      · have := act.still (all x X m (by omega) (by omega)); omega
  have e : (2*S.L+140)*S.h = 131*S.h+2*(S.L+1)*S.h+7*S.h := by ring
  have c2 := sweep (S.L+1) 0 O (by omega) (q+131*S.h+2*(S.L+1)*S.h) le_rfl (by omega)
  obtain ⟨u,u1,u2,w⟩ := ok.busy 0 (q+131*S.h+2*(S.L+1)*S.h+S.h) O (by omega) (by omega)
  obtain ⟨m,m1,m2,s,act⟩ := call 0 u O (by omega) (by omega) w
  have c := (mono 0 O _ m (by omega) (by omega : q+131*S.h+2*(S.L+1)*S.h ≤ m) (by omega)).trans c2
  have r := ok.range 0 m O (by omega) (by omega)
  rcases Nat.lt_or_ge 1 (S.W 0 m) with h|h
  · exact ⟨u+1,by omega,by omega,((act.peak (all 0 O m (by omega) (by omega))).2.2 (by omega)).2 rfl⟩
  · exact ⟨m,by omega,by omega,by omega⟩
#print axioms summit

end Row
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
