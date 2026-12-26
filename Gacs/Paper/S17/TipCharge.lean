module

public import Gacs.Paper.S17.TipBudget
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. The single potentially affected end requires only the first surviving donor's age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

theorem tip_depth {s : Level} (q : Rims s) (r : Bool) (k : ℕ) :
    tipDepth q r k ≤ 42 := by
  have p := q.ends
  unfold delta at p
  unfold tipDepth
  split <;> omega

/-- Each nonempty group of original members has at most
one outermost member in any one direction. -/
theorem unique_shoulder {l : ℕ} {r : Bool} (on : k < j.s.Q) (on' : l < j.s.Q)
    (left : member j.A (Seventeen.baseAt j.A x k) a) (first : j.outwardClear x r k a)
    (right : member j.A (Seventeen.baseAt j.A x l) a) (last : j.outwardClear x r l a) :
    k=l := by
  have h : ¬outwardOf r k l := fun c => first l on' c right
  have g : ¬outwardOf r l k := fun c => last k on c left
  unfold outwardOf at h g
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h g <;> omega

variable {q : Rims j.s}

/-- The charge only needs the age of the outermost survivor at
Purge and any command it already had pending. Its 42 successors
use the measured clock bounds and copy that donor through
actual, earlier grant times. -/
theorem RepairSite.tip_charge (site : j.RepairSite x a q) (f : funded j.s)
    (safe : j.watchedRow x (purged j.A a) (j.warmEnd a q))
    (on : k < j.s.Q) (out : outer j.s k)
    (prior : ∃ m, m+6880000+j.s.Q/2+1 ≤ j.s.U ∧
      j.shoulderBudget x (decide (k ≠ 0)) (purged j.A a) (j.warmEnd a q) m)
    (date : t ∈ Set.Icc (j.observeAt a q) (j.warmEnd a q)) :
    (stateRow j.r j.h x t k).age.on + j.s.Q/2 + 1 < j.s.U := by
  have at' : purged j.A a ≤ t :=
    (le_self_add.trans after_rounds).trans (le_self_add.trans date.1)
  have empty : j.outwardClear x (decide (k ≠ 0)) k t := by
    intro l h g
    unfold outwardOf at g
    unfold outer at out
    split at g <;> simp only [decide_eq_true_eq,ne_eq] at * <;> omega
  have got : member j.A (Seventeen.baseAt j.A x k) t :=
    ((site.domain f safe date).2 k on).1
  have bound : j.warmEnd a q ≤ purged j.A a+100010*j.s.high :=
    paid_observation.trans (add_le_add_left le_self_add _)
  obtain ⟨m,spare,payment⟩ := prior
  have result : (stateRow j.r j.h x t k).age.on < m+(42+1)*160000 :=
    tip_budget (q:=q) f safe site.front.steady bound site.front.outside site.age payment
      on at' date.2 got empty 42 (tip_depth q _ _)
  omega

end Stage

end
end Gacs.Paper.Frontier
