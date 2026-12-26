module

public import Gacs.Paper.S14.PassSize

/-! A locked row for the germ contest of §14.4.

The model is one line of germ cells with a common noise-free clock. In each
stage every home first records its two ends, its size, its growing side and a
fresh random bit. In the growing part a tip takes the next cell when
`G-less` holds against that cell and against the cell behind it, as in
Algorithm 14.16. One capture is one step here. The death and rebirth of
the captured cell, and different clocks, are not modelled.

Homes stand at the spacing `L+A+1-s`, where `L` and `A` are the two largest
arms, so `L+A+1` is the full size 5Q. Each home gains `s` cells on one side,
loses `s` on the other, turns round, and repeats. The random bits are
arbitrary at every stage and have no effect. -/

@[expose] public section

namespace Gacs.Paper.Race.Lock

/-- Address and recorded ends are relative to the centre of the home. -/
structure Cell where
  addr : ℤ
  lo : ℤ
  hi : ℤ
  size : ℤ
  dom : Bool
  dir : Bool

abbrev Row := ℤ → Cell

/-- What the paper and the installed rule leave to the implementation: the side
chosen from the two arm lengths, and the ends first recorded in a new cell. -/
structure Rule where
  L : ℤ
  A : ℤ
  side : ℤ → ℤ → Bool
  bornLo : Cell → ℤ → ℤ
  bornHi : Cell → ℤ → ℤ

variable (r : Rule)

def reached (j : Bool) (c : Cell) : Prop := if j then c.hi = r.A else c.lo = -r.L

/-- Clauses 3 and 4 for `G-less j (a, b)`, both cells in growing ages. -/
def less (j : Bool) (a b : Cell) : Prop :=
  (¬reached r (!j) a ∧ (reached r j b ∨ 5*a.size < 4*b.size)) ∨
  (a.dom = false ∧ b.dom = true ∧
    ((reached r (!j) a ∧ reached r j b) ∨ (¬reached r (!j) a ∧ ¬5*b.size < 4*a.size)))

def sgn (j : Bool) : ℤ := if j then 1 else -1

/-- Algorithm 14.15 inside a growing part. -/
def wants (c : Cell) (j : Bool) : Prop :=
  j = c.dir ∧ 0 ≤ sgn j * c.addr ∧ -r.L < c.addr ∧ c.addr < r.A ∧ |c.addr| < c.size

/-- Algorithm 14.16 at `x`, attacked from side `j`. -/
def taken (c : Row) (x : ℤ) (j : Bool) : Prop :=
  wants r (c (x + sgn j)) (!j) ∧ (c (x + sgn j)).addr ≠ (c x).addr + sgn j ∧
  less r j (c x) (c (x + sgn j)) ∧ less r j (c (x - sgn j)) (c (x + sgn j))

def child (p : Cell) (j : Bool) : Cell :=
  { p with
    addr := p.addr - sgn j
    lo := r.bornLo p (p.addr - sgn j)
    hi := r.bornHi p (p.addr - sgn j) }

open scoped Classical in
noncomputable def tick (c : Row) : Row := fun x =>
  if taken r c x false then child r (c (x + sgn false)) false
  else if taken r c x true then child r (c (x + sgn true)) true
  else c x

/-- The computing part: the true extent of the home, its size, the growing side
and one arbitrary bit for each centre. -/
def Records (bits : ℤ → Bool) (c m : Row) : Prop :=
  ∀ x, ∃ l h, l ≤ (c x).addr ∧ (c x).addr ≤ h ∧
    (∀ a, l ≤ a → a ≤ h → (c (x + (a - (c x).addr))).addr = a) ∧
    (c (x + (l - 1 - (c x).addr))).addr ≠ l-1 ∧
    (c (x + (h + 1 - (c x).addr))).addr ≠ h+1 ∧
    m x = ⟨(c x).addr,l,h,h-l+1,bits (x - (c x).addr),r.side (-l) h⟩

/-- One stage: record, then grow for at least `s` steps. -/
def Stage (s : ℕ) (bits : ℤ → Bool) (c c' : Row) : Prop :=
  ∃ m, Records r bits c m ∧ ∃ k, s ≤ k ∧ c' = (tick r)^[k] m

/-- Homes at spacing `d`, each with its left tip at `-L+o`. -/
def Placed (d o : ℤ) (c : Row) : Prop :=
  ∀ x, (c x).addr = (x + r.L - o) % d - r.L + o

/-- The numbers for which the row locks. A new cell must keep the far end of
its parent, unless only one cell moves in a stage. -/
structure Fits (s : ℕ) (d : ℤ) : Prop where
  one : 1 ≤ s
  left : 2*(s:ℤ) ≤ r.L
  right : 2*(s:ℤ) ≤ r.A
  gap : d = r.L + r.A + 1 - s
  goRight : r.side r.L (r.A - s) = true
  goLeft : r.side (r.L - s) r.A = false
  keepLo : s = 1 ∨ ∀ p a, 0 < a → r.bornLo p a = p.lo
  keepHi : s = 1 ∨ ∀ p a, a < 0 → r.bornHi p a = p.hi

variable {r} {s : ℕ} {d : ℤ} {c m : Row} {bits : ℤ → Bool}

section arithmetic
theorem range (pos : 0 < d) {o : ℤ} (h : Placed r d o c) (x : ℤ) :
    -r.L+o ≤ (c x).addr ∧ (c x).addr ≤ d-1-r.L+o := by
  have a := Int.emod_nonneg (x+r.L-o) pos.ne'
  have b := Int.emod_lt_of_pos (x+r.L-o) pos
  rw [h x]; omega

theorem next (pos : 0 < d) {o : ℤ} (h : Placed r d o c) (x : ℤ) :
    ((c x).addr = d-1-r.L+o ∧ (c (x+1)).addr = -r.L+o) ∨
    ((c x).addr < d-1-r.L+o ∧ (c (x+1)).addr = (c x).addr+1) := by
  have a := Int.emod_nonneg (x+r.L-o) pos.ne'
  have b := Int.emod_lt_of_pos (x+r.L-o) pos
  rw [h x,h (x+1)]
  rcases eq_or_ne ((x+r.L-o)%d) (d-1) with e|e
  · have : (x+1+r.L-o)%d = 0 := by
      have k := Int.emod_add_mul_ediv (x+r.L-o) d
      rw [show x+1+r.L-o = d*((x+r.L-o)/d+1) by rw [mul_add]; omega]
      exact Int.mul_emod_right _ _
    left; omega
  · have : (x+1+r.L-o)%d = (x+r.L-o)%d+1 := by
      have k := Int.emod_add_mul_ediv (x+r.L-o) d
      rw [show x+1+r.L-o = ((x+r.L-o)%d+1) + d*((x+r.L-o)/d) by omega,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    right; omega

theorem run (_pos : 0 < d) {o : ℤ} (h : Placed r d o c) (x a : ℤ)
    (l : -r.L+o ≤ a) (u : a ≤ d-1-r.L+o) : (c (x+(a-(c x).addr))).addr = a := by
  have k := Int.emod_add_mul_ediv (x+r.L-o) d
  have e := h x
  rw [h]
  rw [show x+(a-(c x).addr)+r.L-o = (a+r.L-o) + d*((x+r.L-o)/d) by omega,
    Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem shiftUp (pos : 0 < d) {o : ℤ} (x : ℤ) :
    ((x+r.L-o)%d = 0 ∧ (x+r.L-(o+1))%d = d-1) ∨
    (0 < (x+r.L-o)%d ∧ (x+r.L-(o+1))%d = (x+r.L-o)%d-1) := by
  have a := Int.emod_nonneg (x+r.L-o) pos.ne'
  have b := Int.emod_lt_of_pos (x+r.L-o) pos
  have k := Int.emod_add_mul_ediv (x+r.L-o) d
  rcases eq_or_ne ((x+r.L-o)%d) 0 with e|e
  · left; refine ⟨e,?_⟩
    rw [show x+r.L-(o+1) = (d-1) + d*((x+r.L-o)/d-1) by rw [mul_sub]; omega,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · right; refine ⟨by omega,?_⟩
    rw [show x+r.L-(o+1) = ((x+r.L-o)%d-1) + d*((x+r.L-o)/d) by omega,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
end arithmetic

/-- The recorded row is determined: every home has the same two ends. -/
theorem recorded (pos : 0 < d) {o : ℤ} (h : Placed r d o c) (q : Records r bits c m) (x : ℤ) :
    m x = ⟨(c x).addr,-r.L+o,d-1-r.L+o,d,bits (x-(c x).addr),r.side (r.L-o) (d-1-r.L+o)⟩ := by
  obtain ⟨l,u,a,b,mid,low,high,e⟩ := q x
  have g := range pos h x
  have el : l = -r.L+o := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with k|k
    · have := (range pos h (x+(l-(c x).addr))).1
      rw [mid l le_rfl (a.trans b)] at this
      omega
    · exact low (run pos h x (l-1) (by omega) (by omega))
  have eu : u = d-1-r.L+o := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with k|k
    · exact high (run pos h x (u+1) (by omega) (by omega))
    · have := (range pos h (x+(u-(c x).addr))).2
      rw [mid u (a.trans b) le_rfl] at this
      omega
  subst el; subst eu
  rw [e]
  congr 1
  · ring
  · congr 1; ring

theorem records_exist (pos : 0 < d) {o : ℤ} (h : Placed r d o c) (bits : ℤ → Bool) :
    ∃ m, Records r bits c m := by
  refine ⟨fun x => ⟨(c x).addr,-r.L+o,d-1-r.L+o,(d-1-r.L+o)-(-r.L+o)+1,
    bits (x-(c x).addr),r.side (-(-r.L+o)) (d-1-r.L+o)⟩,fun x => ?_⟩
  have g := range pos h x
  refine ⟨_,_,g.1,g.2,fun a l u => run pos h x a l u,?_,?_,rfl⟩
  · have := (range pos h (x+(-r.L+o-1-(c x).addr))).1
    omega
  · have := (range pos h (x+(d-1-r.L+o+1-(c x).addr))).2
    omega

/-- State after `k` captures to the right. Bits are not mentioned. -/
structure East (r : Rule) (s : ℕ) (d : ℤ) (k : ℕ) (c : Row) : Prop where
  placed : Placed r d k c
  size : ∀ x, (c x).size = d
  dir : ∀ x, (c x).dir = true
  far : k < s → ∀ x, (c x).lo = -r.L
  near : ∀ x, (c x).addr ≤ r.A - s → (c x).hi = r.A - s

structure West (r : Rule) (s : ℕ) (d : ℤ) (k : ℕ) (c : Row) : Prop where
  placed : Placed r d (s-k) c
  size : ∀ x, (c x).size = d
  dir : ∀ x, (c x).dir = false
  far : k < s → ∀ x, (c x).hi = r.A
  near : ∀ x, -r.L + s ≤ (c x).addr → (c x).lo = -r.L + s

theorem east_step (f : Fits r s d) {k : ℕ} (lt : k < s) (e : East r s d k c) :
    East r s d (k+1) (tick r c) := by
  obtain ⟨one,left,right,gap,-,-,keep,-⟩ := f
  have pos : 0 < d := by omega
  have noWest (x : ℤ) : ¬taken r c x true := by
    rintro ⟨⟨a,-⟩,-⟩
    rw [e.dir] at a; exact absurd a (by decide)
  -- only the first cell of a home is taken, whatever the bits are
  have first (x : ℤ) : taken r c x false ↔ (c x).addr = -r.L+k := by
    have n := next pos e.placed (x-1)
    have n' := next pos e.placed x
    rw [sub_add_cancel] at n
    constructor
    · rintro ⟨-,ne,-⟩
      rcases n with n|n
      · exact n.2
      · refine absurd ?_ ne
        change (c (x+-1)).addr = (c x).addr + -1
        rw [show x+-1 = x-1 by ring]; omega
    · intro h
      have far := e.far lt (x-1)
      rcases n with n|n
      · have tip : (c (x-1)).addr = r.A - s + k := by omega
        have hx : (c x).hi = r.A - s := e.near x (by omega)
        have hy : (c (x+1)).hi = r.A - s := e.near (x+1) (by omega)
        refine ⟨?_,?_,?_,?_⟩
        · change wants r (c (x+-1)) true
          rw [show x+-1 = x-1 by ring]
          refine ⟨(e.dir _).symm,?_,by omega,by omega,?_⟩
          · simp only [sgn,ite_true]; omega
          · rw [e.size,tip,abs_of_nonneg (by omega)]; omega
        · change (c (x+-1)).addr ≠ (c x).addr + -1
          rw [show x+-1 = x-1 by ring]; omega
        · left
          change ¬(c x).hi = r.A ∧ ((c (x+-1)).lo = -r.L ∨ _)
          rw [show x+-1 = x-1 by ring]
          exact ⟨by omega,.inl far⟩
        · left
          change ¬(c (x - -1)).hi = r.A ∧ ((c (x+-1)).lo = -r.L ∨ _)
          rw [show x+-1 = x-1 by ring,show x - -1 = x+1 by ring]
          exact ⟨by omega,.inl far⟩
      · have := (range pos e.placed (x-1)).1
        omega
  have val (x : ℤ) : tick r c x = if (c x).addr = -r.L+k then child r (c (x-1)) false else c x := by
    unfold tick
    rw [ite_eq_right (noWest x)]
    simp only [first]
    rfl
  have tip (x : ℤ) (h : (c x).addr = -r.L+k) : (c (x-1)).addr = r.A - s + k := by
    have n := next pos e.placed (x-1)
    rw [sub_add_cancel] at n
    have := (range pos e.placed (x-1)).1
    omega
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun lt' x => ?_,fun x => ?_⟩
  · have up := shiftUp (r:=r) pos (o:=(k:ℤ)) x
    have h := e.placed x
    rw [val]
    push_cast
    split_ifs with a
    · have t := tip x a
      change (c (x-1)).addr - -1 = _
      omega
    · omega
  · rw [val]; split_ifs
    · exact e.size _
    · exact e.size _
  · rw [val]; split_ifs
    · exact e.dir _
    · exact e.dir _
  · rw [val]; split_ifs with cut
    · change r.bornLo _ _ = _
      rcases keep with a|a
      · omega
      · rw [a _ _ (by have t := tip x cut; change 0 < (c (x-1)).addr - -1; omega)]; exact e.far lt _
    · exact e.far lt _
  · rw [val]; split_ifs with a
    · intro b
      have t := tip x a
      change (c (x-1)).addr - -1 ≤ _ at b
      omega
    · exact e.near x

theorem east_rest (f : Fits r s d) (e : East r s d s c) : tick r c = c := by
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  have gap := f.gap
  funext x
  unfold tick
  rw [ite_eq_right,ite_eq_right]
  · rintro ⟨⟨a,-⟩,-⟩
    rw [e.dir] at a; exact absurd a (by decide)
  · rintro ⟨⟨-,-,-,a,-⟩,ne,-⟩
    change (c (x+-1)).addr < r.A at a
    change (c (x+-1)).addr ≠ (c x).addr + -1 at ne
    rw [show x+-1 = x-1 by ring] at a ne
    have n := next pos e.placed (x-1)
    rw [sub_add_cancel] at n
    omega

theorem west_step (f : Fits r s d) {k : ℕ} (lt : k < s) (e : West r s d k c) :
    West r s d (k+1) (tick r c) := by
  obtain ⟨one,left,right,gap,-,-,-,keep⟩ := f
  have pos : 0 < d := by omega
  have noEast (x : ℤ) : ¬taken r c x false := by
    rintro ⟨⟨a,-⟩,-⟩
    rw [e.dir] at a; exact absurd a (by decide)
  have last (x : ℤ) : taken r c x true ↔ (c x).addr = r.A - k := by
    have n := next pos e.placed x
    have n' := next pos e.placed (x-1)
    rw [sub_add_cancel] at n'
    constructor
    · rintro ⟨-,ne,-⟩
      rcases n with n|n
      · omega
      · exact absurd n.2 ne
    · intro h
      have far := e.far lt (x+1)
      rcases n with n|n
      · have tip : (c (x+1)).addr = -r.L + s - k := by omega
        have hx : (c x).lo = -r.L + s := e.near x (by omega)
        have hy : (c (x-1)).lo = -r.L + s := e.near (x-1) (by omega)
        refine ⟨?_,?_,?_,?_⟩
        · refine ⟨(e.dir _).symm,?_,?_,?_,?_⟩
          · change 0 ≤ -1 * (c (x+1)).addr; omega
          · change _ < (c (x+1)).addr; omega
          · change (c (x+1)).addr < _; omega
          · change |(c (x+1)).addr| < _
            rw [e.size,tip,abs_of_nonpos (by omega)]; omega
        · change (c (x+1)).addr ≠ (c x).addr + 1; omega
        · left; exact ⟨by change ¬(c x).lo = -r.L; omega,.inl far⟩
        · left; exact ⟨by change ¬(c (x-1)).lo = -r.L; omega,.inl far⟩
      · have := (range pos e.placed (x+1)).2
        omega
  have val (x : ℤ) : tick r c x = if (c x).addr = r.A - k then child r (c (x+1)) true else c x := by
    unfold tick
    rw [ite_eq_right (noEast x)]
    simp only [last]
    rfl
  have tip (x : ℤ) (h : (c x).addr = r.A - k) : (c (x+1)).addr = -r.L + s - k := by
    have n := next pos e.placed x
    omega
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun lt' x => ?_,fun x => ?_⟩
  · have up := shiftUp (r:=r) pos (o:=(s:ℤ)-(k+1)) x
    rw [show (s:ℤ)-(k+1)+1 = s-k by ring] at up
    have h := e.placed x
    have b := Int.emod_lt_of_pos (x+r.L-((s:ℤ)-(k+1))) pos
    rw [val]
    push_cast
    split_ifs with a
    · have t := tip x a
      change (c (x+1)).addr - 1 = _
      omega
    · omega
  · rw [val]; split_ifs
    · exact e.size _
    · exact e.size _
  · rw [val]; split_ifs
    · exact e.dir _
    · exact e.dir _
  · rw [val]; split_ifs with cut
    · change r.bornHi _ _ = _
      rcases keep with a|a
      · omega
      · rw [a _ _ (by have t := tip x cut; change (c (x+1)).addr - 1 < 0; omega)]; exact e.far lt _
    · exact e.far lt _
  · rw [val]; split_ifs with a
    · intro b
      have t := tip x a
      change _ ≤ (c (x+1)).addr - 1 at b
      omega
    · exact e.near x

theorem west_rest (f : Fits r s d) (e : West r s d s c) : tick r c = c := by
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  have gap := f.gap
  funext x
  unfold tick
  rw [ite_eq_right,ite_eq_right]
  · rintro ⟨⟨-,-,a,-⟩,ne,-⟩
    change _ < (c (x+1)).addr at a
    change (c (x+1)).addr ≠ (c x).addr + 1 at ne
    have n := next pos e.placed x
    omega
  · rintro ⟨⟨a,-⟩,-⟩
    rw [e.dir] at a; exact absurd a (by decide)

theorem reach {P : ℕ → Row → Prop} (step : ∀ k c, k < s → P k c → P (k+1) (tick r c))
    (rest : ∀ c, P s c → tick r c = c) (h : P 0 c) {k : ℕ} (le : s ≤ k) :
    P s ((tick r)^[k] c) := by
  have a : ∀ i, i ≤ s → P i ((tick r)^[i] c) := by
    intro i
    induction i with
    | zero => exact fun _ => h
    | succ i ih =>
      intro lt
      rw [Function.iterate_succ_apply']
      exact step i _ lt (ih (Nat.le_of_succ_le lt))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [Function.iterate_add_apply,Function.iterate_fixed (rest _ (a s le_rfl))]
  exact a s le_rfl

theorem goes_east (f : Fits r s d) (h : Placed r d 0 c) {c' : Row}
    (g : Stage r s bits c c') : Placed r d s c' := by
  obtain ⟨m,q,k,le,rfl⟩ := g
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  have v := recorded pos h q
  have gap := f.gap
  have start : East r s d 0 m := by
    refine ⟨fun x => ?_,fun x => by rw [v],fun x => ?_,fun _ x => by rw [v]; simp,fun x _ => ?_⟩
    · rw [v]; exact h x
    · rw [v]
      change r.side (r.L-0) (d-1-r.L+0) = true
      rw [show r.L-0 = r.L by ring,show d-1-r.L+0 = r.A-s by omega]; exact f.goRight
    · rw [v]; change d-1-r.L+0 = _; omega
  exact (reach (P:=East r s d) (fun _ _ lt => east_step f lt) (fun _ => east_rest f) start le).placed

theorem goes_west (f : Fits r s d) (h : Placed r d s c) {c' : Row}
    (g : Stage r s bits c c') : Placed r d 0 c' := by
  obtain ⟨m,q,k,le,rfl⟩ := g
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  have v := recorded pos h q
  have gap := f.gap
  have start : West r s d 0 m := by
    refine ⟨fun x => ?_,fun x => by rw [v],fun x => ?_,fun _ x => ?_,fun x _ => by rw [v]⟩
    · rw [v]; simpa using h x
    · rw [v]
      change r.side (r.L-s) (d-1-r.L+s) = false
      rw [show d-1-r.L+(s:ℤ) = r.A by omega]; exact f.goLeft
    · rw [v]; change d-1-r.L+(s:ℤ) = _; omega
  simpa using
    (reach (P:=West r s d) (fun _ _ lt => west_step f lt) (fun _ => west_rest f) start le).placed

/-- **The lock.** Start with homes at spacing `L+A+1-s` whose left arms are
finished. Whatever bits are drawn at whatever centre in whatever stage, every
home always records the same size, `s` short of full, and no cell ever records
both ends. Yet each home gains `s` cells in each stage. -/
theorem forever (f : Fits r s d) (c : ℕ → Row) (bits : ℕ → ℤ → Bool)
    (start : Placed r d 0 (c 0)) (runs : ∀ i, Stage r s (bits i) (c i) (c (i+1))) (i : ℕ) :
    Placed r d (if Even i then 0 else (s:ℤ)) (c i) ∧
    ∀ m, Records r (bits i) (c i) m → ∀ x,
      (m x).size = r.L + r.A + 1 - s ∧ ¬((m x).lo = -r.L ∧ (m x).hi = r.A) := by
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  have gap := f.gap
  have one := f.one
  have at_ : Placed r d (if Even i then 0 else (s:ℤ)) (c i) := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      by_cases h : Even i
      · rw [ite_eq_left h] at ih
        rw [ite_eq_right (by rw [Nat.even_add_one]; exact not_not_intro h)]
        exact goes_east f ih (runs i)
      · rw [ite_eq_right h] at ih
        rw [ite_eq_left (Nat.even_add_one.mpr h)]
        exact goes_west f ih (runs i)
  refine ⟨at_,fun m q x => ?_⟩
  rw [recorded pos at_ q x]
  refine ⟨gap,?_⟩
  rintro ⟨a,b⟩
  change -r.L+_ = -r.L at a
  change d-1-r.L+_ = r.A at b
  omega

/-- Such histories exist for every choice of the bits. -/
theorem exists_forever (f : Fits r s d) (bits : ℕ → ℤ → Bool) :
    ∃ c : ℕ → Row, Placed r d 0 (c 0) ∧ ∀ i, Stage r s (bits i) (c i) (c (i+1)) := by
  have pos : 0 < d := by have := f.left; have := f.right; have := f.gap; omega
  let V := {c : Row // Placed r d 0 c ∨ Placed r d s c}
  have go (i : ℕ) (v : V) : ∃ v' : V, Stage r s (bits i) v.1 v'.1 := by
    rcases v.2 with h|h
    · obtain ⟨m,q⟩ := records_exist pos h (bits i)
      have g : Stage r s (bits i) v.1 ((tick r)^[s] m) := ⟨m,q,s,le_rfl,rfl⟩
      exact ⟨⟨_,.inr (goes_east f h g)⟩,g⟩
    · obtain ⟨m,q⟩ := records_exist pos h (bits i)
      have g : Stage r s (bits i) v.1 ((tick r)^[s] m) := ⟨m,q,s,le_rfl,rfl⟩
      exact ⟨⟨_,.inl (goes_west f h g)⟩,g⟩
  choose nxt ok using go
  let z : V := ⟨fun x => ⟨(x+r.L-0)%d-r.L+0,0,0,0,false,false⟩,.inl fun _ => rfl⟩
  exact ⟨fun i => (Nat.rec z (fun i v => nxt i v) i : V).1,fun _ => rfl,fun i => ok i _⟩

end Gacs.Paper.Race.Lock


