module

public import Gacs.Paper.S17.Guard

/-! Lemma 17.2 part 4. The finite-state motion and its trajectory
in integer coordinates. Physical ages are integrated using the exact
signed difference (8.5). There is no unbounded field in the rule. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y : Cell s} {a b : ℤ} {k : Bool}

/-- Integration of the actual age difference preserves the congruence
with the next letter. -/
theorem project (p : represents x a) (y : Cell s) :
    represents y (a + Fourteen.offset x.age y.age) := by
  have : NeZero s.U := ⟨by have := Fifteen.long_age s; omega⟩
  unfold represents at p ⊢
  have z : ((Fourteen.offset x.age y.age:ℤ):ZMod s.U) =
      (y.age.val:ZMod s.U) - (x.age.val:ZMod s.U) := (Eight.representative _).2.2
  rw [Int.cast_add,p,z,add_sub_cancel]

/-- A unit signed slope suffices to compute its exact difference by
a local short-residue test. -/
theorem measured (h : Matched x y k) (p : represents x a) (q : represents y b) (r : Bool)
    (m : |potential r y b - potential r x a| ≤ 1) :
    jump r x y = potential r y b - potential r x a := by
  have n := neighbours h
  have t := Fifteen.long_age s
  apply jump_lift p q
  all_goals
    cases r <;> simp only [potential,signed,height,Bool.false_eq_true,ite_false,ite_true,
      abs_le] at m <;> omega

/-- Integrating the finite guarded assignment gives exactly the
height update used for the correction wave. -/
theorem written (u : Input (Marked s)) (m : Bool → Depth)
    (e : y.addr = u.center.addr) (w : y.age = correct u m)
    (g : u.center.raise = k) (a : ℤ) :
    potential k y (a + Fourteen.offset u.center.age y.age) =
      if moves u m then potential k u.center.toCell a + 2 else potential k u.center.toCell a := by
  unfold correct at w
  split_ifs at w ⊢
  · rw [w,g,Fifteen.adjusted,show (sign k).sign = sign k by cases k <;> decide]
    exact increase e
  · rw [w,(offset_zero _ _).mpr rfl,add_zero]
    simp [potential,height,centerDist,e]

structure Beam (s : Level) where
  d : ℕ
  toward : Bool
  rise : Bool
  cell : ℕ → ℕ → Marked s
  service : ℕ → ℕ → Bool
  depth : ℕ → ℕ → Bool → Depth
  start : ℕ → ℤ
  initial : ∀ i, represents (cell 0 i).toCell (start i)
  members : ∀ t i, i < d → Matched (cell t i).toCell (cell t (i+1)).toCell (!toward)
  links : ∀ i, i < d → siblings (cell 0 i).toCell (cell 0 (i+1)).toCell (!toward)
  short : ∀ i, i < d → |2*(start (i+1) - start i)| < s.U

variable (v : Beam s)

def timeAt : ℕ → ℕ → ℤ
  | 0, i => v.start i
  | t+1, i => timeAt t i + Fourteen.offset (v.cell t i).age (v.cell (t+1) i).age

def line (t i : ℕ) := potential v.rise (v.cell t i).toCell (timeAt v t i)

/-- The entire integrated trajectory represents the displayed modular
ages, even across a work-period cut. -/
theorem represents_line (t i : ℕ) : represents (v.cell t i).toCell (timeAt v t i) := by
  induction t with
  | zero => exact v.initial i
  | succ t ih => exact project ih _

/-- The actual sibling chain entering the procedure supplies the
initial slope invariant on either side of the break. -/
theorem initial_slope : slope (line v 0) v.d := by
  intro i p
  have d := abs_lt.mp (v.short i p)
  have g := joined_height (v.members 0 i p) (v.initial i) (v.initial (i+1)) d.1 d.2.le
    (v.links i p)
  unfold line potential signed
  simp only [timeAt]
  split <;> omega

def bank : Bank := ⟨v.d,line v,v.service,initial_slope v⟩

/-- A signed unit slope reconstructs a physical sibling edge on
every link of the shoulder at the specified time. -/
theorem chain_links {t : ℕ} (g : slope (line v t) v.d) (i : ℕ) (p : i < v.d) :
    siblings (v.cell t i).toCell (v.cell t (i+1)).toCell (!v.toward) := by
  have e := g i p
  apply adjacent (v.members t i p) (represents_line v t i) (represents_line v t (i+1))
  unfold line potential signed at e
  split at e <;> omega

end
end Gacs.Paper.Seventeen
