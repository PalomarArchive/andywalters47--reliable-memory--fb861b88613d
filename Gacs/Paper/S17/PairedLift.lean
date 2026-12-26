module

public import Gacs.Paper.S17.HeightsInFlight

/-! §14.23 → §16.4. Choose local lifts aligned on the last observed edge, even when earlier modular ages differed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

open Gacs.Paper.Seventeen
variable {X Y : ℕ → Marked s} {D₀ : ℕ → Time} {m n k : ℕ}
    {α β : ℤ} {r : Bool} {H : Time}

/-- Shift one lifted column by a constant multiple of the
period to match a prescribed representative at any date. -/
theorem at_index {n : ℕ} (col : ℕ → Marked s) {z : ℤ}
    (p : represents (col n).toCell z) :
    ∃ w, represents (col 0).toCell w ∧ unroll col w n = z := by
  let k : ℤ := (col 0).age.val
  let d := z - unroll col k n
  have init : represents (col 0).toCell k := by simp [represents,k]
  have same := residue init n
  have eq : (d : ZMod s.U) = 0 := by
    unfold d
    rw [Int.cast_sub,p,same,sub_self]
  have shift (i : ℕ) : unroll col (k+d) i = unroll col k i + d := by
    induction i with
    | zero => rfl
    | succ i ih => rw [unroll,unroll,ih,add_right_comm]
  refine ⟨k+d,?_,?_⟩
  · unfold represents
    rw [Int.cast_add,eq,add_zero]
    exact init
  rw [shift]
  unfold d
  omega

/-- The recorded one-clock changes bound the distance between
any two observations of a single lifted history. -/
theorem walk_lift (f : Warm X Y r D₀ H n) (l : m ≤ k) (h : k ≤ n) :
    |unroll X α k - unroll X α m| ≤ (k:ℤ)-m := by
  induction k,l using Nat.le_induction with
  | base => simp
  | succ i g ih =>
    have p := abs_le.mp (ih (Nat.le_of_succ_le h))
    have step := abs_le.mp (f.unit i h)
    rw [unroll,abs_le]
    omega

/-- Align at k and retain congruence throughout. Individual
earlier reads as far as four combined jumps away remain in
the domain of the signed shortest difference. -/
theorem lift_now (f : Warm X Y r D₀ H n) (g : Warm Y X (!r) D₀ H n) (h : k ≤ n)
    (near : siblings (X k).toCell (Y k).toCell r) :
    ∃ α β, represents (X 0).toCell α ∧ represents (Y 0).toCell β ∧
      linked (liftedLevel X α k) (liftedLevel Y β k) ∧
      ∀ i, i ≤ k → k ≤ i+4 → |unroll Y β i - unroll X α i| ≤ 9 := by
  let c : ℤ := (X k).age.val
  have ck : represents (X k).toCell c := by simp [represents,c]
  obtain ⟨a,la,ea⟩ := at_index X ck
  obtain ⟨b,lb,eb⟩ := at_index Y (project ck (Y k).toCell)
  have ok : |unroll Y b k - unroll X a k| ≤ 1 := by
    rw [eb,ea,add_sub_cancel_left]
    exact sibling_offset near
  have ht : 20 < s.U := by have := stages s; unfold Level.U; omega
  have size := abs_le.mp ok
  refine ⟨a,b,la,lb,joined_height (f.neighbors _ h) (residue la k) (residue lb k)
    (by omega) (by omega) near,?_⟩
  intro i l t
  have left := abs_le.mp (walk_lift (α:=a) f l h)
  have right := abs_le.mp (walk_lift (α:=b) g l h)
  rw [abs_le]
  omega

/-- Adjacent members always have opposite height parity. -/
theorem different_lifts (p : Matched (X i).toCell (Y i).toCell r) :
    liftedLevel X α i ≠ liftedLevel Y β i := by
  have step := neighbours p
  unfold liftedLevel levels Seventeen.height
  omega

end
end Gacs.Paper.Seventeen.Locus
