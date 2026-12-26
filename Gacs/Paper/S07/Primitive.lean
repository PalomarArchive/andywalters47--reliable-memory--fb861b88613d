module

public import Gacs.Paper.S07.Switches

/-! The four local event functions in Definition 7.19.
Take B = 1 and the upper time one, including the cases of lower
time one and one half in Example 7.20 and Theorem 7.4. The pair
is not artificially clipped at the right end of a test window. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section


inductive Primitive
  | short
  | long
  | comput
  | coin (j : Bool)

def duration : Primitive → Time
  | .short | .long => 1
  | .comput | .coin _ => 2

def charge (ε : ℝ) : Primitive → ℝ≥0∞
  | .coin _ => ENNReal.ofReal (1/2+ε)
  | _ => ENNReal.ofReal ε

def authorized (i : Primitive) (V : Rectangle) :=
  V.right = V.left + 1 ∧ V.high = V.low + duration i ∧
    ∃ a : ℚ, (V.low:ℝ) = a

variable {q : ℕ} (Tr : MarkedRule q) (l : Time) (h : History ℤ (Word (q+1)))
    (x : ℤ) (a : Time)

def tooShort :=
  ∃ u v, a < u ∧ u < v ∧ v ≤ a+l ∧ switch h x u ∧ switch h x v ∧ v < u+l

def tooLong := ¬∃ u, a < u ∧ u ≤ a+1 ∧ switch h x u

def observedAt (u v : Time) :=
  ∃ t, u < t ∧ t ≤ v-l/2 ∧ Det (h x v) = Tr (triple (atTime h t) x)

def computed := ∃ u v, pairAt h x a u v ∧ observedAt Tr l h x u v

def chosen (j : Bool) := ∃ u v, pairAt h x a u v ∧ Rand (h x v) = j

def primitiveEvent : Primitive → Prop
  | .short => tooShort l h x a
  | .long => tooLong h x a
  | .comput => ¬computed Tr l h x a
  | .coin j => chosen h x a j

variable {Tr : MarkedRule q} {l : Time} {w : Paths (q+1)} {x : ℤ} {a : Time}

/-- No lower dwell-time failure can occur on a held discrete
history when the lower bound is at most one. -/
theorem no_short (small : l ≤ 1) : ¬tooShort l (hold w) x a := by
  rintro ⟨u,v,_,lt,_,p,r,b⟩
  exact b.not_ge ((add_le_add_right small u).trans (grid_gap w p r lt))

/-- A missing switch throughout (a,a+1] implies the state
remained unchanged at the first integer update. -/
theorem missing (no : tooLong (hold w) x a) : w (⌊a⌋₊+1) x = w ⌊a⌋₊ x := by
  by_contra ne
  exact no ⟨_,Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le zero_le) _,
    (grid_switch _ _ _).mpr ne⟩

/-- A correct time-marked deterministic update changes the
letter regardless of how the random bit was obtained. -/
theorem marked_change (mark : timeMark Tr) {n : ℕ}
    (good : Det (w (n+1) x) = Tr (localRow line w n x)) : w (n+1) x ≠ w n x :=
  fun e => repeated Tr mark (localRow line w n x) e good

/-- A good second update after two actual consecutive grid
switches realizes the observation interval on p. 72, by reading
the entire predecessor triple at the midpoint of the dwell. -/
theorem midpoint (small : l ≤ 1) {n : ℕ}
    (good : Det (w (n+1) x) = Tr (localRow line w n x)) :
    observedAt Tr l (hold w) x n (n+1) := by
  refine ⟨n+1/2,lt_add_of_pos_right _ (by norm_num),?_,?_⟩
  · apply le_tsub_of_add_le_left
    have e : l/2 ≤ 1/2 := div_le_div_of_nonneg_right small (by norm_num)
    calc
      l/2 + (n + 1/2) ≤ 1/2 + (n + 1/2 : Time) := add_le_add_left e _
      _ = n + 1 := by ring
  · rw [half_read,← Nat.cast_succ,hold,Nat.floor_natCast]
    exact good

/-- If the two attempted updates are correct, the computation
test succeeds at the actual pair of switching dates. -/
theorem two_correct (mark : timeMark Tr) (small : l ≤ 1)
    (f : a ≠ 0 → Det (w (⌊a⌋₊+1) x) = Tr (localRow line w ⌊a⌋₊ x))
    (s : Det (w (attempt a+1) x) = Tr (localRow line w (attempt a) x)) :
    computed Tr l (hold w) x a :=
  ⟨_,_,grid_pair w (a := a) (fun e => marked_change mark (f e))
    (marked_change mark s),midpoint small s⟩

/-- With these same two correct attempts the coin clause sees
exactly the second output bit. Missing switches on other paths
remain in the definition of the event. -/
theorem two_coin (mark : timeMark Tr) (j : Bool)
    (f : a ≠ 0 → Det (w (⌊a⌋₊+1) x) = Tr (localRow line w ⌊a⌋₊ x))
    (s : Det (w (attempt a+1) x) = Tr (localRow line w (attempt a) x)) :
    chosen (hold w) x a j ↔ Rand (w (attempt a+1) x) = j := by
  have pair := grid_pair w (a := a) (fun e => marked_change mark (f e))
    (marked_change mark s)
  constructor
  · rintro ⟨u,v,p,eq⟩
    rw [(pair_unique p pair).2,← Nat.cast_succ,hold,Nat.floor_natCast] at eq
    exact eq
  · intro e
    exact ⟨_,_,pair,by rw [← Nat.cast_succ,hold,Nat.floor_natCast]; exact e⟩

end
end Gacs.Paper.Seven
