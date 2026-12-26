module

public import Gacs.Paper.Frontier.DuetChainBody

/-! In a paid window the physical colony need only have linked
membership. A work-period split may remain in the resulting row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open WorkBand.Cycle.Shelter.Duet.FirstInk Cradle.Glass
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1200000

theorem cohort_of_addressed {s : Level} {L U : Layer} {r : Reader s L U}
    {h : History ℤ L.S} {c : Controls r} {M : Ten.Rob L.S L.D} {x : ℤ} {u : Time}
    (w : M.B = s.B) (letter : M.L = L.L)
    (g : Fifteen.Ground (scene r h c M))
    (z : Seventeen.addressed (scene r h c M) x u) : Nineteen.cohort r h x u := by
  unfold Seventeen.addressed at z
  rw [sameRow w] at z
  refine ⟨z.1,?_⟩
  intro i hi
  refine ⟨?_,(z.2 i hi).1⟩
  rw [←letter]
  apply (g.letters _ _).1
  change (c.actor (h (Nineteen.place s x i) u)).toCell.kind.live
  rw [c.observed]
  exact z.1.1.1 i hi

namespace WorkBand.Cycle.Shelter.Duet.FirstInk.Spine.Passage.Chain

theorem PaidBand.cohort {g : Goal} {j : MachineStage g} {o : ℤ} {a t : Time}
    (W : PaidBand (g:=g) j o a t) :
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+3*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+3*j.s.high), Nineteen.cohort j.r j.h o z := by
  obtain ⟨v,start,stop,run⟩ := closedBand W.panel le_rfl
  refine ⟨v,start,stop,?_⟩
  intro z range
  have band := W.whole ⟨start.trans range.1,range.2.trans stop⟩ (run z range)
  exact cohort_of_addressed (M:=j.M) (c:=j.c) rfl rfl j.ground band

theorem PaidBand.patientCohort {g : Goal} {j : MachineStage g} {o : ℤ} {a t : Time}
    (W : PaidBand (g:=g) j o a t) :
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+900000000001*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+900000000001*j.s.high), Nineteen.cohort j.r j.h o z := by
  obtain ⟨v,start,stop,run⟩ := longBand W.panel le_rfl
  refine ⟨v,start,stop,?_⟩
  intro z range
  have band := W.whole ⟨start.trans range.1,range.2.trans stop⟩ (run z range)
  exact cohort_of_addressed (M:=j.M) (c:=j.c) rfl rfl j.ground band

end WorkBand.Cycle.Shelter.Duet.FirstInk.Spine.Passage.Chain
end
end Gacs.Paper.Frontier
