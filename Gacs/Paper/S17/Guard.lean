module

public import Gacs.Paper.S17.Height

/-! Lemma 17.2 part 4 supplies the synchronized links used in §20.
The directed version of 14.23. Retain the sign of the requested age
adjustment as part of a Frozen mark. A move checks the marked rear
sibling and both height differences. A linked neighbour must be
frozen with the same adjustment sign. A sharp break can have opposite
signs on its two sides. All tests use the three old records. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

structure Marked (s : Level) extends Cell s where
  raise : Bool
  deriving Fintype

def signed (k : Bool) (a : ℤ) := if k then a else -a

def potential (k : Bool) (x : Cell s) (a : ℤ) := signed k (height x a)

def jump (k : Bool) (x y : Cell s) :=
  signed k (2 * Fourteen.offset x.age y.age + centerDist y - centerDist x)

def agreesAt (x y : Marked s) :=
  y.frozen.val ≠ 0 ∧ y.raise = x.raise

def listens (u : Input (Marked s)) (m : Bool → Depth) (j : Bool) :=
  points u.center.frozen j ∧ points (u.side (!j)).frozen j ∧
  1 < (m (!j)).val ∧ (∀ r, u.adjacent r ∧ Matched u.center.toCell (u.side r).toCell r) ∧
  agreesAt u.center (u.side (!j)) ∧
  jump u.center.raise u.center.toCell (u.side (!j)).toCell = 1 ∧
  0 < jump u.center.raise u.center.toCell (u.side j).toCell ∧
  (1 < jump u.center.raise u.center.toCell (u.side j).toCell ∨ agreesAt u.center (u.side j))

def moves (u : Input (Marked s)) (m : Bool → Depth) := ∃ j, listens u m j

def correct (u : Input (Marked s)) (m : Bool → Depth) :=
  if moves u m then adjust u.center.age (sign u.center.raise) else u.center.age

variable {x y : Cell s} {a b : ℤ} {k : Bool}

/-- The finite guard evaluates the signed height difference, including
across the cut, using the shortest representative of the age difference. -/
theorem jump_lift (p : represents x a) (q : represents y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) :
    jump k x y = potential k y b - potential k x a := by
  rw [jump,delta_lift p q m n]
  cases k <;> simp [potential,signed,height] <;> ring

/-- The changing age is one unit in the requested direction even
if the stored modular age wraps. No other lift is required. -/
theorem advances (p : represents x a) (q : y.age = adjust x.age (sign k)) :
    represents y (a + sign k) := by
  have : NeZero s.U := ⟨by have := Fifteen.long_age s; omega⟩
  unfold represents at p ⊢
  rw [Int.cast_add,p,q]
  simp only [adjust,ZMod.natCast_zmod_val]
  cases k <;> simp [sign]

/-- One modular step raises the signed height by exactly two. -/
theorem increase (p : y.addr = x.addr) :
    potential k y (a + sign k) = potential k x a + 2 := by
  cases k <;> simp [potential,signed,height,centerDist,p,sign] <;> omega

variable {u : Input (Marked s)} {m : Bool → Depth} {j : Bool}

/-- The direction of the frozen mark fixes the only possible test. -/
theorem along (h : points u.center.frozen j) : moves u m ↔ listens u m j := by
  refine ⟨?_,fun r => ⟨_,r⟩⟩
  rintro ⟨v,r⟩
  have p := r.1
  have : v = j := by
    cases v <;> cases j <;> simp [points] at h p ⊢ <;> omega
  exact this ▸ r

/-- Once both rear marks are in place, each local clock update is
precisely a strict minimum correction, also at a true break. -/
theorem responds (a : points u.center.frozen j) (b : points (u.side (!j)).frozen j)
    (p : 1 < (m (!j)).val)
    (q : ∀ r, u.adjacent r ∧ Matched u.center.toCell (u.side r).toCell r)
    (l : agreesAt u.center (u.side (!j)))
    (r : 1 < jump u.center.raise u.center.toCell (u.side j).toCell ∨
      agreesAt u.center (u.side j))
    (f : |jump u.center.raise u.center.toCell (u.side (!j)).toCell| ≤ 1) :
    moves u m ↔ ∀ t, 0 < jump u.center.raise u.center.toCell (u.side t).toCell := by
  rw [along a]
  unfold listens
  constructor
  · rintro ⟨_,_,_,_,_,y,z,_⟩ t
    have e : t = j ∨ t = !j := by cases t <;> cases j <;> decide
    rcases e with rfl|rfl
    · exact z
    rw [y]
    decide
  intro h
  have e := h (!j)
  exact ⟨a,b,p,q,l,by rw [abs_le] at f; omega,h j,r⟩

/-- Against any currently paired neighbour, even outside a settled
repair, a correction needs a frozen endpoint of matching sign and
a difference of one in the intended direction. -/
theorem checks (h : moves u m) (r : Bool)
    (w : |jump u.center.raise u.center.toCell (u.side r).toCell| ≤ 1) :
    agreesAt u.center (u.side r) ∧ jump u.center.raise u.center.toCell (u.side r).toCell = 1 := by
  obtain ⟨j,_,_,_,_,p,v,t,l⟩ := h
  have e : r = j ∨ r = !j := by cases r <;> cases j <;> decide
  rcases e with rfl|rfl
  · rw [abs_le] at w
    exact ⟨l.resolve_left (by omega),by omega⟩
  exact ⟨p,v⟩

end
end Gacs.Paper.Seventeen
