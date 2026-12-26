module

public import Gacs.Paper.Uniform.LiveParityTerm

/-! §19.1. The two nested multiplication scans use the
actual elapsed ticket, including the accumulator reset. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace}

theorem accum (S : ℕ → Wire.Row d) (f : Fin n → Wire.Row d)
    (h : ∀ i : Fin n, S (i.val+1) = Wire.plus (S i.val) (f i)) :
    S n = Wire.plus (S 0) (Wire.total f) := by
  apply Wire.injective
  rw [Wire.value_plus,Wire.value_total]
  induction n with
  | zero => simp
  | succ n ih =>
    have last := h (Fin.last n)
    rw [Fin.val_last] at last
    rw [Fin.sum_univ_castSucc,last,Wire.value_plus,
      ih (fun i => f i.castSucc) (fun i => h i.castSucc),add_assoc]
def cell (w a b : ℕ) := 1 + (a*w+b)*ticks w

theorem finalCell (w : ℕ) : cell w w 0 = productCost w := by
  simp [cell,productCost]

theorem nextCell (w a b : ℕ) : cell w a (b+1) = cell w a b + ticks w := by
  unfold cell
  rw [← Nat.add_assoc,Nat.succ_mul,Nat.add_assoc]

theorem rowCell (w a : ℕ) : cell w (a+1) 0 = cell w a w := by
  simp [cell,Nat.succ_mul]

theorem fits (a b : Fin w) : cell w a b + ticks w ≤ productCost w := by
  have h : a.val*w+(b.val+1) ≤ w*w := by
    have k := Nat.mul_le_mul_right w a.isLt
    rw [Nat.succ_mul] at k
    omega
  rw [← nextCell]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem selected (a b : Fin w) {z : ℕ} (u : z < ticks w) :
    product w (cell w a b + z) = pair w a b z := by
  have h : 0 < w := Nat.zero_lt_of_lt a.isLt
  have g : 0 < ticks w := by unfold ticks;omega
  unfold cell
  funext i
  rw [product,ite_eq_right (by omega), show 1+(a.val*w+b.val)*ticks w+z-1 =
      (a.val*w+b.val)*ticks w+z by omega]
  rw [Nat.mul_comm a.val w,Nat.mul_comm (_ + _) (ticks w),
    Nat.mul_add_div g,Nat.div_eq_of_lt u,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt u]
  dsimp only
  rw [Nat.mul_add_div h,Nat.div_eq_of_lt b.isLt,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]

theorem preserved {z : ℕ} (p : Plays w x t (productCost w) (product w))
    (i : Fin w) (e : k < Slot.boxes) (off : k < acc ∨ sum < k) (limit : z ≤ productCost w) :
    x (t+z) i k = x t i k := by
  have q : Plays w x t z (product w) := fun j b => p j (b.trans_le limit)
  refine q.unchanged e i.isLt ?_
  intro j _
  rw [product]
  split
  · exact other _ (by unfold sum acc at *;omega)
  exact untouched _ _ _ _ _ off


end
end Gacs.Paper.Uniform.Live.Parity

