module

public import Gacs.Paper.Uniform.LiveParityTable

/-! §19.1. The complete finite sequence of lane orders
implements exactly Wire.mul. The columns run in parallel over
all packet-bit positions and the scalar subtrack, each on its
own input pair. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace}

theorem reset (p : Plays w x t (productCost w) (product w)) (i : Fin w) :
    x (t+1) i acc = false := by
  have h := p 0 (by unfold productCost;omega) i i.isLt acc (by decide)
  rw [product,ite_eq_left rfl,written,actBit] at h
  exact h

theorem product_change (p : Plays (RS.width d) x t (productCost (RS.width d))
    (product (RS.width d))) (a b : Fin (RS.width d)) :
    sheet d x (t+cell (RS.width d) a (b.val+1)) acc =
      Wire.plus (sheet d x (t+cell (RS.width d) a b) acc)
        (Wire.mask (x t a left && x t b right) (Wire.reduce d (a.val+b.val))) := by
  have h := pairAt a b (p.block (fits a b) (fun _ e => selected a b e))
  have l := (Nat.le_add_right _ _).trans (fits a b)
  rw [preserved p a (by decide) (by decide) l,preserved p b (by decide) (by decide) l] at h
  rw [nextCell,← Nat.add_assoc]
  exact h

theorem product_row (p : Plays (RS.width d) x t (productCost (RS.width d))
    (product (RS.width d))) (a : Fin (RS.width d)) :
    sheet d x (t+cell (RS.width d) (a.val+1) 0) acc =
      Wire.plus (sheet d x (t+cell (RS.width d) a 0) acc)
        (Wire.total fun b : Fin (RS.width d) =>
          Wire.mask (x t a left && x t b right) (Wire.reduce d (a.val+b.val))) := by
  rw [rowCell]
  exact accum (fun j => sheet d x (t+cell (RS.width d) a j) acc) _ (product_change p a)

theorem product_result (p : Plays (RS.width d) x t (productCost (RS.width d))
    (product (RS.width d))) :
    sheet d x (t+productCost (RS.width d)) acc =
      Wire.mul (sheet d x t left) (sheet d x t right) := by
  have all := accum (fun j => sheet d x (t+cell (RS.width d) j 0) acc) _ (product_row p)
  rw [finalCell] at all
  have z : sheet d x (t+cell (RS.width d) 0 0) acc = Wire.blank d := by
    funext i
    simpa only [sheet,cell,zero_mul,zero_add,add_zero,Wire.blank] using reset p i
  rw [all,z,Wire.mul,Wire.cache_id]
  funext i
  simp only [Wire.plus,Wire.blank,Bool.false_xor]
  rfl


end
end Gacs.Paper.Uniform.Live.Parity

