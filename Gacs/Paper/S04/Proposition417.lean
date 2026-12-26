module

public import Gacs.Paper.S04.Configuration

/-! Gács, math/0003117v2, Proposition 4.17, pp. 31–32.
Counterexample on the literal general quantifiers, as
announced before restricting the implication in #3987.
The lower input is forced at every position. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

def binaryVacancy : Vacancy Bool := ⟨{false},false,rfl⟩
def everyThird (x : ℤ) : Bool := decide (x%3 = 0)
def constantOne : Config ℤ Bool := fun _ => true

/-- The proposed upper row is occupied exactly at bases
divisible by three. -/
theorem occupied_third (x : ℤ) : occupied binaryVacancy (everyThird x) ↔ x%3 = 0 := by
  simp [occupied,binaryVacancy,everyThird]

/-- The width-three cells are nonoverlapping and cover every
integer without any gaps. -/
theorem adjacent_thirds :
    separated binaryVacancy (3*1) everyThird ∧ coversLine binaryVacancy (3*1) everyThird := by
  constructor
  · intro x y on other lt
    rw [occupied_third] at on other
    omega
  · intro y
    exact ⟨y-y%3,(occupied_third _).mpr (by omega),by unfold body; rw [Set.mem_Ico]; omega⟩

/-- The elementary tripling of page 27 places one at every
lower site, so the choice of fill outside colonies is irrelevant. -/
theorem all_ones : emits tripling binaryVacancy 1 everyThird constantOne := by
  intro x on
  have h : everyThird x = true := decide_eq_true (occupied_third x |>.mp on)
  rw [h]
  rfl

/-- Every sliding majority window returns one. Every site has
a conflicting nonvacant candidate one step to its right, so the
whole decoded row consists of zeros. -/
theorem all_deleted : decodeConfig tripling binaryVacancy 1 constantOne = fun _ => false := by
  have on (x : ℤ) : occupied binaryVacancy (raw tripling 1 constantOne x) :=
    Ne.symm Bool.false_ne_true
  funext x
  have e : conflict binaryVacancy (3*1) (raw tripling 1 constantOne) x :=
    ⟨x+1,by omega,by rw [add_sub_cancel_left]; decide,on _⟩
  rw [decodeConfig,filterConflicts,ite_eq_left ⟨on x,e⟩]
  rfl

/-- Proposition 4.17 does not hold for every block code, even
with uniquely occupied complete tiling and one vacancy type. -/
theorem proposition417_failure :
    separated binaryVacancy (3*1) everyThird ∧
    coversLine binaryVacancy (3*1) everyThird ∧
    emits tripling binaryVacancy 1 everyThird constantOne ∧
    decodeConfig tripling binaryVacancy 1 constantOne ≠ everyThird := by
  refine ⟨adjacent_thirds.1,adjacent_thirds.2,all_ones,?_⟩
  rw [all_deleted]
  exact fun eq => Bool.false_ne_true (congrFun eq 0)

end
end Gacs.Paper
