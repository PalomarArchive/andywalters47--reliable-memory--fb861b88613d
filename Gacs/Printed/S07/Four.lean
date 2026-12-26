module

public import Gacs.Printed.S07.Collapse
public import Gacs.Printed.S07.Guard

/-! A four-symbol positive table for the two-window objection to
Propositions 7.11 and 7.12. BUILDER's selector, following the
full-support and endpoint checks by FRESH and VERIFIER. This
version works directly on the reviewed infinite-line path space. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

def four := Strong.uniform 2

def flip (a : Word 2) (i : Fin 2) : Word 2 :=
  fun j => if j = i then !(a j) else a j

/-- Flipping one of the bits always changes the letter. -/
theorem changed (a : Word 2) (i : Fin 2) : flip a i ≠ a := by
  intro h
  have e := congrFun h i
  simp [flip] at e

/-- The two possible single-bit changes are distinct. -/
theorem different (a : Word 2) : flip a 0 ≠ flip a 1 := by
  intro h
  have e := congrFun h 0
  simp [flip] at e

def singleFlip : Choice four where
  eligible r := {flip r.2.1 0,flip r.2.1 1}
  desired r := {flip r.2.1 0}
  sub _ := Set.singleton_subset_iff.mpr (Or.inl rfl)
  possible r s h := by
    refine ⟨?_,Strong.uniform_positive _ _ _⟩
    rcases h with rfl | h
    · exact changed _ _
    · exact (show s = flip r.2.1 1 from h).symm ▸ changed _ _

/-- Every possible output on any predecessor triple has mass 1/4. -/
theorem four_entry (r : Triple 2) (a : Word 2) : four.entry r a = 1/4 := by
  norm_num [four,Strong.uniform,Strong.scale,capacity]

/-- The same mass expressed as an event in the categorical law. -/
theorem four_singleton (r : Triple 2) (a : Word 2) :
    probability four r {a} = ENNReal.ofReal (1/4) := by
  rw [probability_sum]
  simp [four_entry]

/-- The eligible mass is 1/2 for every triple. In particular,
no quotient in the definition of this price is indeterminate. -/
theorem eligible_mass (r : Triple 2) :
    probability four r (singleFlip.eligible r) = ENNReal.ofReal (1/2) := by
  have e : singleFlip.eligible r = {flip r.2.1 0} ∪ {flip r.2.1 1} := by
    ext; simp [singleFlip,or_comm]
  rw [e,probability,measure_union (by simp [different]) (measurableSet_singleton _)]
  change probability four r {flip r.2.1 0} + probability four r {flip r.2.1 1} = _
  rw [four_singleton,four_singleton,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The printed maximum conditional probability of the chosen
single-bit flip is exactly one half. -/
theorem half_price : ceiling four singleFlip.toQuestion = ENNReal.ofReal (1/2) := by
  have e (r : Triple 2) : ratio four singleFlip.toQuestion r = ENNReal.ofReal (1/2) := by
    rw [ratio,eligible_mass]
    change probability four r {flip r.2.1 0} / _ = _
    rw [four_singleton,← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  simp [ceiling,e]

def picked : Kind (Choice four) := .test singleFlip

def marked := {w : Paths 2 | w 2 0 = flip (w 1 0) 0}
def early := {w : Paths 2 | w 1 0 ∈ ({flip (w 0 0) 0,flip (w 0 0) 1} : Set (Word 2))}

/-- On (1,2] the integer-date test succeeds exactly when the
update at time two flips bit zero of the preceding letter. -/
theorem grid_marked : g (gridTests four) (picked,firstBox) = marked := by
  ext w
  change w ∈ (gridTests four).event singleFlip (col 0 1 2) ↔ _
  rw [example75 _ _ _ (by decide)]
  constructor
  · rintro ⟨j,_,⟨lo,hi⟩,_,yes⟩
    rw [show j = 1 by omega] at yes
    exact yes
  · intro yes
    refine ⟨1,?_,⟨le_rfl,by decide⟩,singleFlip.sub _ yes,yes⟩
    exact fun j hj t => hj.not_ge t.1.1

/-- A literal real-time scan succeeds on the same event except
when the previous update already made an eligible flip. -/
theorem literal_marked : g (literalTests four) (picked,firstBox) = marked ∩ earlyᶜ := by
  change g (gridTests four) (picked,firstBox) ∩ {w | ¬scan singleFlip.eligible 0 w ((1:ℕ):Time)} = _
  rw [grid_marked,Nat.cast_one]
  have e (w : Paths 2) : scan singleFlip.eligible 0 w 1 ↔ w ∈ early := by
    rw [← Nat.cast_one (R := Time)]
    exact scan_succ singleFlip.eligible 0 w 0
  ext w
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,e,Set.mem_compl_iff]

end
end Gacs.Printed.Seven
