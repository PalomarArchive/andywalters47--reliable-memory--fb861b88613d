module

public import Gacs.Paper.S14.Stage

/-! Algorithm 14.12 and the two assignments on p.135.
Edge = 0 uses the consecutive-address test of p.172
in the indicated neighborhood. Here the cfor is read
as in D9.8, counting an else branch as unconditional. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

set_option synthInstance.maxSize 1024

abbrev Ends (s : Level) := Bool → Address s

structure Sprout (s : Level) extends Actor s where
  ends : Ends s
  dir : Bool
  deriving Fintype

variable {s : Level} (e : Ends s)

def measureSize : ℤ := (e true).val - (e false).val

def chooseDir : Bool := decide ((e true).val ≤ (e false).val)

/-- A reversed endpoint report cannot be stored
exactly in the nonnegative size field. Every ordered
report fits, strictly below the number of sites 5Q. -/
theorem representable :
    (∃ n : GSize s, (n.val:ℤ) = measureSize e ∧ n.val < 5*s.Q) ↔
      (e false).val ≤ (e true).val := by
  have l := (e false).property
  have r := (e true).property
  rw [Set.mem_Ico] at l r
  unfold measureSize
  constructor
  · rintro ⟨n,t,_⟩
    omega
  · intro t
    let n : GSize s :=
      ⟨((e true).val - (e false).val).toNat,by omega⟩
    exact ⟨n,by dsimp [n]; omega,by dsimp [n]; omega⟩

/-- The written arg min of addresses picks left
on every strictly ordered pair and right on a tie. -/
theorem argmin :
    (chooseDir e = true ↔ (e true).val ≤ (e false).val) ∧
    (chooseDir e = false ↔ (e false).val < (e true).val) := by
  simp [chooseDir]

variable (u : Input (Sprout s))

def onActors : Input (Actor s) :=
  ⟨u.center.toActor,fun j => (u.side j).toActor,u.adjacent⟩

def passing := u.center.kind = .germ ∧ ¬gGrowing u.center.toCell

def edgeZero (j : Bool) := (u.side j).addr.val = u.center.addr.val + sign j

def passEnd (j : Bool) : Address s :=
  if edgeZero u j then (u.side j).ends j else u.center.addr

def passDir (j : Bool) :=
  if outward u.center.toCell j then (u.side (!j)).dir else u.center.dir

def sizeBody (j : Bool) : Sprout s :=
  {u.center with
    ends := Function.update u.center.ends j (passEnd u j)
    dir := passDir u j}

def passGermSize := if passing u then sizeBody u false else u.center

/-- On the cfor reading the right address field
never changes. This includes an edge where the
alternative would record the current address. -/
theorem right_unchanged : (passGermSize u).ends true = u.center.ends true := by
  by_cases h : passing u <;> simp [passGermSize,h,sizeBody]

/-- In the same reading, the grow direction never
propagates on the right half of the germ. -/
theorem dir_unchanged (r : center s < u.center.addr.val) :
    (passGermSize u).dir = u.center.dir := by
  by_cases h : passing u <;>
    simp [passGermSize,h,sizeBody,passDir,outward,not_lt_of_ge r.le]

/-- Correctly known endpoints of a singleton give
a zero size by the formula on p.135, independently
of the propagation convention. -/
theorem measured_singleton (x : Address s) (a : ∀ j, e j = x) :
    measureSize e = 0 ∧ chooseDir e = true := by
  simp [measureSize,chooseDir,a]

end
end Gacs.Paper.Fourteen
