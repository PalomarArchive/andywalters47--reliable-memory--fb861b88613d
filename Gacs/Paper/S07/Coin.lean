module

public import Gacs.Paper.S07.FirstBudget
public import Gacs.Paper.S07.Selected

/-! Definition 7.19, Example 2.15. A q-bit deterministic field
and one fresh bit. The table and the two projected fields are
defined directly on the words of the reviewed homogeneous target. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ}

abbrev MarkedRule (q : ℕ) := Triple (q+1) → Word q

def Det (w : Word (q+1)) : Word q := fun i => w i.castSucc
def Rand (w : Word (q+1)) := w (Fin.last q)
def attach (d : Word q) (j : Bool) : Word (q+1) := Fin.snoc d j

/-- The deterministic part of a combined record is the supplied word. -/
theorem det_attach (d : Word q) (j : Bool) : Det (attach d j) = d := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => Bool) j d i

/-- The single last bit of a combined record is the supplied random bit. -/
theorem rand_attach (d : Word q) (j : Bool) : Rand (attach d j) = j :=
  Fin.snoc_last (α := fun _ => Bool) j d

/-- The projections recover all bits of the state. -/
theorem attach_back (w : Word (q+1)) : attach (Det w) (Rand w) = w := by
  ext i
  induction i using Fin.lastCases with
  | last => exact rand_attach _ _
  | cast i => exact congrFun (det_attach _ _) i

/-- The two outcomes in a fair toss are distinct states. -/
theorem outcomes (d : Word q) : attach d false ≠ attach d true := by
  intro e
  have h := congrArg Rand e
  simp [rand_attach] at h

variable (Tr : MarkedRule q)

def timeMark := ∀ r, Tr r ≠ Det r.2.1

def fair : Table (q+1) where
  entry r s := (if attach (Tr r) false = s then 1/2 else 0) +
    (if attach (Tr r) true = s then 1/2 else 0)
  range r s := by split <;> split <;> norm_num
  total r := by rw [Finset.sum_add_distrib]; norm_num

/-- Each of the two legitimate outputs has mass exactly one half. -/
theorem fair_entry (r) (j : Bool) :
    (fair Tr).entry r (attach (Tr r) j) = 1/2 := by
  cases j <;> simp [fair,outcomes _,(outcomes _).symm]

/-- All other letters have probability zero in the unperturbed law. -/
theorem fair_other (r) (s : Word (q+1)) (h : Det s ≠ Tr r) :
    (fair Tr).entry r s = 0 := by
  have ne (j) : attach (Tr r) j ≠ s := fun e => h (e ▸ det_attach (Tr r) j)
  simp [fair,ne]

/-- On a time-marking rule, any unchanged state necessarily
violates the deterministic transition. -/
theorem repeated (h : timeMark Tr) (r) {s : Word (q+1)} (e : s = r.2.1) :
    Det s ≠ Tr r := e.symm ▸ (h r).symm

variable {Tr : MarkedRule q} {ε : ℝ} {Q : Table (q+1)}

/-- For every nearby table and every input, the two prescribed
letters each still carry at least half minus the entrywise error. -/
theorem fair_lower (h : Strong.Near (fair Tr) Q ε) (r) (j : Bool) :
    1/2 - ε ≤ Q.entry r (attach (Tr r) j) := by
  have a := (abs_le.mp (h r (attach (Tr r) j))).1
  rw [fair_entry] at a
  linarith

end
end Gacs.Paper.Seven
