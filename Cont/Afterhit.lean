module

public import Cont.Sitebirth
public import Cont.Spaced
public import Cont.Cluster
public import Cont.Recut

/-! **A bare row stays bare through one hit.** The hit may put claims on a few pitches. They spread by one pitch in a quarter of a
dwell, so they fill a short piece of the row when the strip is clean again. A short piece always dies out. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k c : ℤ} {a N n m w : ℕ}

/-- The numbers of a short piece. -/
theorem few_sums {q h V w : ℕ} (H0 : 0 < h) (wide : 160000000000000000 ≤ q) (w2 : w ≤ 2000)
    (hV : V = 221*(3200007*h+4*h+2+(6000*h+4*h+2))) :
    (q+Erosion.price (w+2) (12*1000000001))*V+1 < 1000000000*(q*h) := by
  have V1 : V ≤ 708530199*h := by omega
  have p1 : Erosion.price (w+2) (12*1000000001) ≤ 4400000000000 := by unfold Erosion.price; omega
  have x1 := Nat.mul_le_mul_right h wide
  calc (q+Erosion.price (w+2) (12*1000000001))*V+1 ≤ (q+4400000000000)*(708530199*h)+1 :=
        Nat.succ_le_succ (Nat.mul_le_mul (by omega) V1)
    _ = 708530199*(q*h)+4400000000000*708530199*h+1 := by ring
    _ < 1000000000*(q*h) := by
        generalize q*h = x at *
        omega

end
end Gacs.Paper.SteadyBirth
