module

public import Gacs.Paper.Gap15.Countdown
public import Gacs.Paper.S15.Running

/-! G → 15.12 and 15.16 → 16.3. An amortized clock for any number of failed healing arms, charging both phases of Die at p₂. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- The position is measured in sites of spacing B. Debt counts
the consecutive failed revivals still outside the previous endpoint.
It is a proof index. It can be zero on an initially numbered cell. -/
structure Tip (s : Level) where
  x : ℤ
  read : FrontRead s
  debt : ℕ
  witnessed : debt ≤ read.u.center.healing.val

def outCost : ℕ := markDelay+6
def returnCost : ℕ := 2*p₂+6
def armCost : ℕ := (healSpan+1)*(outCost+returnCost)
def growDelay : ℕ := 3*armCost

variable {s : Level} (v w : Tip s)

def flag := v.read.u.center.decaying
def base := v.x + (v.debt:ℤ)

def stage (f : Bool) (k : ℕ) : ℕ :=
  if f then (healSpan+1)*outCost + (healSpan-k)*returnCost
  else k*outCost

/-- Time already spent on the current arm. After reaching the
tip there is still one unmarked timeout before the first return. -/
def paidSteps : ℤ := base v * armCost + stage (flag v) v.debt

def retreatCost := if flag v then returnCost else outCost+returnCost

/-- The physical numbering bounds the length still to unwind. -/
theorem debt_bound : v.debt ≤ healSpan :=
  le_trans v.witnessed (Nat.le_of_lt_succ v.read.u.center.healing.isLt)

/-- At an arbitrary endpoint the remaining return and already
covered phases together fit one whole arm allowance. -/
theorem local_budget : stage (flag v) v.debt + retreatCost v ≤ armCost := by
  have l := debt_bound v
  unfold stage retreatCost armCost
  cases flag v <;> norm_num [outCost,returnCost,markDelay,p₂,p₀,healSpan,delta] at * <;> omega

/-- A successful outward revival consumes one available height
and is impossible from an already decaying donor. -/
theorem outward_credit (x : w.x = v.x-1) (e : w.debt = v.debt+1) (u : flag v = false) :
    paidSteps v + outCost ≤ paidSteps w := by
  have a : base w = base v := by unfold base; omega
  have l := debt_bound w
  rw [paidSteps,paidSteps,a,add_assoc,u]
  gcongr
  unfold stage
  cases flag w <;> norm_num [outCost,returnCost,markDelay,p₂,p₀,healSpan,delta] at * <;> omega

/-- A return to a marked ancestor pays even for an unmarked tip
that first needed to set Decaying. Several deaths may be skipped. -/
theorem inward_credit (e : base v = base w) (l : w.debt < v.debt) (u : flag w = true) :
    paidSteps v + retreatCost v ≤ paidSteps w := by
  have d := debt_bound v
  rw [paidSteps,paidSteps,e,add_assoc,u]
  gcongr
  unfold stage retreatCost
  cases flag v <;> norm_num [outCost,returnCost,markDelay,p₂,p₀,healSpan,delta] at * <;> omega

/-- Passing the old endpoint funds a complete restart, even if
every new cell starts another maximal revival arm. -/
theorem pass_credit (e : base v < base w) :
    paidSteps v + retreatCost v ≤ paidSteps w := by
  have a := local_budget v
  unfold paidSteps
  norm_num [armCost,outCost,returnCost,markDelay,p₂,p₀,healSpan,delta] at a ⊢
  omega

end
end Gacs.Paper.Gap15
