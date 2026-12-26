module

public import Gacs.Paper.Uniform.LiveParityReciprocal

/-! §19.1. The local contribution to a parity column first
multiplies its actual data bit-plane by that column's numerator
and then the inverse selected at its check point. A displaced
check position contributes zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def raw (n i src : ℕ) : ℕ → Act :=
  if i < n then fromSlot src else constant (fun _ => false)

def weightOps (w n j i src : ℕ) : ListAt := fun r =>
  if r < 9 then coeffOps n j i numerator r
  else if r < 18 then coeffOps n j (n+j) denominator (r-9)
  else if r < 18 + 2*w then reciprocalOps (r-18)
  else if r = 18 + 2*w then ⟨raw n i src,fromSlot numerator,weighted⟩
  else ⟨fromSlot weighted,fromSlot inverse,contribution⟩

def work (w : ℕ) := 18 + 2*w + 1 + 1
def charge (w : ℕ) := work w * cost w

def Weight (d : ℕ) (x : Trace) (t n : ℕ) (j : Check) (i src : ℕ) :=
  Runs (RS.width d) x t (work (RS.width d)) (weightOps (RS.width d) n j i src)

variable {x : Trace} {q src : ℕ} {z : Check}

theorem register (w n j i src r : ℕ) :
    numerator ≤ (weightOps w n j i src r).dest ∧
    (weightOps w n j i src r).dest ≤ contribution := by
  unfold weightOps
  split
  · unfold coeffOps;split <;> dsimp only <;> decide
  split
  · unfold coeffOps;split <;> dsimp only <;> decide
  split
  · rw [rec_dest]; decide
  split <;> dsimp only <;> decide

variable (p : Weight d x t n z q src)
include p

theorem frac_top :
    sheet d x (cut (RS.width d) t (18 + 2*RS.width d)) numerator =
      Wire.coeff n z (Wire.point d q) := by
  have a : Runs (RS.width d) x t 9 (coeffOps n z q numerator) := by
    have h := slice (show Runs _ _ _ _ _ from p) (u:=0) (v:=9)
      (g:=coeffOps n z q numerator) (by unfold work;omega)
      (by intro k e; rw [zero_add,weightOps,ite_eq_left e])
    rwa [cut_zero] at h
  let ops := fun r => weightOps (RS.width d) n z q src (9+r)
  have b := slice (show Runs _ _ _ _ _ from p)
    (u:=9) (v:=9+2*RS.width d) (g:=ops) (by unfold work;omega) (fun _ _ => rfl)
  have h := unchanged b (k:=numerator) (by unfold Keeps;decide) (by
    intro r e
    unfold ops weightOps
    rw [ite_eq_right (by omega)]
    split
    · unfold coeffOps;split <;> dsimp only <;> decide
    rw [ite_eq_left (by omega),rec_dest]
    decide)
  rw [← cut_add,show 9+(9+2*RS.width d) = 18+2*RS.width d by omega] at h
  exact h.trans (coefficient a (by decide) (by decide))

theorem frac_bottom :
    sheet d x (cut (RS.width d) t (18 + 2*RS.width d)) inverse =
      Wire.reciprocal (Wire.coeff n z (Wire.point d (n+z.val))) := by
  have a := slice (show Runs _ _ _ _ _ from p)
    (u:=9) (v:=9) (g:=coeffOps n z (n+z.val) denominator)
    (by unfold work;omega) (by
      intro k e
      rw [weightOps,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left])
  have b := slice (show Runs _ _ _ _ _ from p)
    (u:=18) (v:=2*RS.width d) (g:=reciprocalOps) (by unfold work;omega) (by
      intro k e
      rw [weightOps,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        Nat.add_sub_cancel_left])
  have ha := coefficient a (by decide) (by decide)
  rw [← cut_add] at ha
  rw [cut_add,invert b,ha]


end
end Gacs.Paper.Uniform.Live.Parity

