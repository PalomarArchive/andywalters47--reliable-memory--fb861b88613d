module

public import Gacs.Printed.S07.Canonical
public import Gacs.Printed.S07.Example73
public import Gacs.Printed.S07.Obstruction

/-! Why (7.13)'s second inequality cannot be used alone after
losing (7.11). One alternative for each exact transition pays
only the alternative that actually occurred. No failure of the
conditional theorem with its original strong premise is claimed. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

def parent := col 0 0 4
abbrev Outcome := Word 2 × Triple 2
abbrev Index := Fin (Fintype.card Outcome)
def number := Fintype.equivFin Outcome

def observed (w : Paths 2) : Index := number (w 2 0,localRow line w 1 0)

def label (i : Index) : Kind (Exact 2) :=
  .test (.alpha (number.symm i).1 (number.symm i).2)

/-- Each alternative is identified by the triple at date one
and the output at date two. Exactly one alternative is realized. -/
theorem alternative_eq (i : Index) :
    g (exactTests four) (label i,firstBox) = {w | observed w = i} := by
  ext w
  change w ∈ (exactTests four).event (.alpha _ _) (col 0 1 (1+1)) ↔ observed w = i
  rw [alpha_event,half_read]
  have u : hold w 0 (↑(1:ℕ)+1) = w 2 0 := by
    rw [hold,Nat.floor_add_one zero_le,Nat.floor_natCast]
  rw [u,observed,← number.eq_symm_apply,and_comm]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

/-- Every alternative can be recognized before the second window. -/
theorem recognizable (i : Index) :
    MeasurableSet[(natural ℤ 2).know 3] {w | observed w = i} := by
  have hp : Past 2 {w | observed w = i} := by
    have m : Measurable observed :=
      (measurable_of_finite number).comp
        ((Strong.read_point 2 0).prodMk (Strong.read_local line 1 0))
    refine ⟨measurableSet_eq_fun m measurable_const,?_⟩
    intro w v eq t
    change observed v = i
    change observed w = i at t
    simpa only [observed,localRow,eq 2 le_rfl,eq 1 (by decide)] using t
  exact (natural ℤ 2).increasing (by norm_num : (↑(2:ℕ) : Time) ≤ 3) _
    ((past_iff 2 _).mpr hp)

def selector (i : Index) :=
  chooseTwo (natural ℤ 2).increasing (label i) _ (recognizable i)

/-- Both selection dates lie strictly inside the parent time projection. -/
theorem dates (i : Index) (a : Bool) (w : Paths 2) :
    (selector i a).atDate w ∈ times (region parent) := by
  refine ⟨(0,_),?_,rfl⟩
  cases a <;> norm_num [selector,chooseTwo,fixed,branch,parent,region,col]

/-- The selected rectangles both fit in the parent window. -/
theorem boxes (i : Index) (a : Bool) (w : Paths 2) :
    contained ((selector i a).choose w).2 parent := by
  have v : contained firstBox parent := by
    rintro z ⟨x,l,r⟩
    exact ⟨x,lt_trans (by norm_num [firstBox,col,parent]) l,
      r.trans (by norm_num [firstBox,col,parent])⟩
  have u : contained secondBox parent := by
    rintro z ⟨x,l,r⟩
    exact ⟨x,lt_trans (by norm_num [secondBox,col,parent]) l,r⟩
  cases a
  · by_cases hw : observed w = i
    · simpa [selector,chooseTwo,branch,hw] using u
    · simpa [selector,chooseTwo,branch,hw] using u
  · exact v

def lookup (i : Index) (a : Bool) : Call (natural ℤ 2).know parent (Exact 2) where
  interval := span
  select := selector i a
  inside := dates i a
  contained := boxes i a

def bailout : Expansion (natural ℤ 2).know parent (Exact 2) where
  n := Fintype.card Outcome
  k _ := 2
  term i j := lookup i (decide (j = 0))
  disjoint := by
    intro i w j _ k _ ne
    have second : ((selector i false).choose w).2 = secondBox := by
      by_cases hw : observed w = i <;> simp [selector,chooseTwo,branch,hw]
    fin_cases j <;> fin_cases k <;> try contradiction
    · change separated firstBox ((selector i false).choose w).2
      rw [second]
      exact two_disjoint
    · change separated ((selector i false).choose w).2 firstBox
      rw [second]
      exact two_disjoint.symm

end
end Gacs.Printed.Seven
