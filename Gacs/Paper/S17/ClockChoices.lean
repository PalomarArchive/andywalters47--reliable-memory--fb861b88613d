module

public import Gacs.Paper.S17.EndRow
public import Gacs.Paper.Control.Living

/-! 17.2 → physical writer histories. Distinguish actual signed adjustments, ordinary March and last-age resets before applying the paired edge proof. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y z : Marked s} {r : Bool}
    {X Y : ℕ → Marked s} {n L i j k : ℕ} {u : ℤ}

/-- The measured operation effecting a change of age. The
cut case includes the same delayed, nonbreaking forward
test as ordinary March on retained members. -/
inductive ClockAction (x y z : Marked s) (r : Bool) (c : Counter p₁) : Prop
  | sync (m : Bool → Depth) (p : Input (Marked s))
      (here : p.center = x) (there : p.side r = y)
      (movesNow : moves p m) (age : z.age = adjust x.age (sign x.raise))
  | march (p : Input (Cell s))
      (here : p.center = x.toCell) (there : p.side r = y.toCell)
      (adjacent : p.adjacent r) (due : (Thirteen.march p c).1 ≠ p.center)
      (age : z.age.val = x.age.val+1)
  | finish (last : x.age.val = s.U-1) (reset : z.age.val = 0) (cold : x.frozen.val = 0) (due : c.val = 1)
      (paid : y.kind = .member → siblings x.toCell y.toCell r →
        Control.acceptsCut x.toCell y.toCell)

/-- These are the two ways a last-age reset can pass its
ordinary sibling check. The nearer neighbor may already have
crossed over, or the farther neighbor may be at the final age. -/
abbrev resetSide (x y : Cell s) := Control.acceptsCut x y

/-- It suffices to test the actual two neighboring ages at a
cut and retain the sender's color. No earlier ages are tested. -/
theorem reset_link (m : Matched x.toCell y.toCell r)
    (loc : z.addr = x.addr) (member₀ : z.kind = .member)
    (color : z.color = x.color) (reset : z.age.val = 0)
    (side : resetSide x.toCell y.toCell) : siblings z.toCell y.toCell r := by
  have valid : Matched z.toCell y.toCell r :=
    ⟨⟨member₀,by rw [loc]; exact m.this.2⟩,m.that,
      by rw [loc]; exact m.next,color.trans m.fit⟩
  have zero : represents z.toCell 0 := by simp [represents,reset]
  rcases side with ⟨closer,cut⟩|⟨closer,last⟩
  · exact adjacent valid zero (b:=0) (by simp [represents,cut])
      (by have := neighbours valid; unfold height; omega)
  have old : represents y.toCell (-1) := by
    have end₀ := Fifteen.long_age s
    have off := (Fifteen.cut_offset last reset).2
    have p := project zero y.toCell
    rwa [off,zero_add] at p
  have below : centerDist z.toCell < centerDist y.toCell := by
    unfold centerDist
    rw [loc]
    exact closer
  exact adjacent valid zero old (by have := neighbours valid; unfold height; omega)

/-- Unwrap the actual clock columns by summing their successive
signed age differences. This adds nothing to the physical state. -/
def unroll (X : ℕ → Marked s) (u : ℤ) : ℕ → ℤ
  | 0 => u
  | k+1 => unroll X u k + offset (X k).age (X (k+1)).age

/-- Every signed age in the comparison projects to the exact
finite field at that observation, including both directions of wrap. -/
theorem residue (init : represents (X 0).toCell u) (n : ℕ) :
    represents (X n).toCell (unroll X u n) := by
  induction n with
  | zero => exact init
  | succ n ih => exact project ih _

/-- Where the column is physically held, its unwrapped age remains fixed. -/
theorem unroll_hold (start : j ≤ k) (same : ∀ i, j ≤ i → i ≤ k → X i = X j) :
    unroll X u k = unroll X u j := by
  induction k,start using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [unroll,same _ (by omega) le_rfl,same _ h (by omega),
      (offset_zero _ _).mpr rfl,add_zero]
    exact ih (fun _ l e => same _ l (by omega))

/-- The exact age charge of an ordinary March write. -/
theorem one_step (a : z.age.val = x.age.val+1) : offset x.age z.age = 1 := by
  have n := Fifteen.long_age s
  rw [direct_offset x.age z.age (by omega) (by omega)]
  omega

end
end Gacs.Paper.Seventeen
