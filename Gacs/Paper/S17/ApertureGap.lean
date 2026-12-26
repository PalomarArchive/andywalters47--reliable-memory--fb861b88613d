module

public import Gacs.Paper.S17.WarmRepair
public import Gacs.Paper.S17.RidgeReserve
public import Gacs.Paper.S17.RidgeFront
public import Gacs.Paper.S17.ScarAll

/-! §17.2. Locate a seam in its actual connected opening, allowing old members inside the damaged strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r g : Rims j.s}

/-- The two nearest surviving pitches around a disputed edge.
Adjacent survivors count as an opening of length zero. -/
structure Surround (j : Stage p d) (x : ℤ) (t : Time) (r g : Rims j.s) (k : ℕ) : Prop where
  low : r.L ≤ g.L
  high : g.R ≤ r.R
  left : 0 < g.L
  right : g.R < j.s.Q
  first : g.L ≤ k+1
  last : k < g.R
  before : member j.A (Seventeen.baseAt j.A x (g.L-1)) t
  after : member j.A (Seventeen.baseAt j.A x g.R) t
  holes : ∀ l, g.L ≤ l → l < g.R → ¬member j.A (Seventeen.baseAt j.A x l) t

/-- Old life on the outer two pieces supplies both delimiters.
No connectedness of the corrupted set or later survivors is used. -/
theorem surround (left : 0 < r.L) (right : r.R < j.s.Q)
    (before : member j.A (Seventeen.baseAt j.A x (r.L-1)) t)
    (after : member j.A (Seventeen.baseAt j.A x r.R) t)
    (start : r.L ≤ k+1) (stop : k < r.R) :
    ∃ g, j.Surround x t r g k := by
  let M := fun n => member j.A (Seventeen.baseAt j.A x n) t
  have L : ∃ n, ∃ l ≤ k, k = l+n ∧ M l :=
    ⟨k-(r.L-1),r.L-1,by omega,by omega,before⟩
  have R : ∃ n, ∃ l > k, l = k+1+n ∧ M l :=
    ⟨r.R-(k+1),r.R,stop,by omega,after⟩
  obtain ⟨h,hk,dh,alive⟩ := Nat.find_spec L
  obtain ⟨w,kw,dw,kept⟩ := Nat.find_spec R
  have gap : Nat.find L ≤ k-(r.L-1) :=
    Nat.find_min' L ⟨r.L-1,by omega,by omega,before⟩
  have end' : Nat.find R ≤ r.R-(k+1) :=
    Nat.find_min' R ⟨r.R,stop,by omega,after⟩
  have small := r.middle left right
  let g : Rims j.s := ⟨h+1,w,by omega,by omega,by omega,by intros;omega⟩
  refine ⟨g,?_⟩
  constructor
  · change r.L ≤ h+1; omega
  · change w ≤ r.R; omega
  · exact Nat.succ_pos _
  · change w < _;omega
  · exact Nat.succ_le_succ hk
  · exact kw
  · exact alive
  · exact kept
  intro l hl lw live
  change h+1 ≤ l at hl
  change l < w at lw
  rcases le_or_gt l k with b|b
  · have := Nat.find_min' L (m:=k-l) ⟨l,b,by omega,live⟩
    omega
  have := Nat.find_min' R (m:=l-(k+1)) ⟨l,b,by omega,live⟩
  omega
end Stage

end
end Gacs.Paper.Frontier
