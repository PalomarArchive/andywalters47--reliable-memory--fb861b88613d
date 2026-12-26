module

public import Gacs.Paper.Time19.PressureMaxGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem coversBoth {s : Level} {a : Ends s} (h : population a = (↑(5*s.Q:ℕ):ℤ)) :
    ∀ r, (a r).val = germEnd s r := by
  have l := (a false).property
  have m := (a true).property
  rw [Set.mem_Ico] at l m
  unfold population measureSize at h
  intro r
  cases r <;> simp [germEnd] <;> omega

theorem MaxCount.ends (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c u) :
    ∀ r, limitAt e c k u r = germEnd e.j.s r := by
  have x := (complete.mp (h.read.1.ready seed ok.clear ok.cap le_rfl)).2.count
  change (reading e c k u:ℤ) = _ at x
  rw [h.width] at x
  exact coversBoth x.symm

theorem everyPitch : EveryPitch := by
  intro seed g e c u ok k h i
  have limit := h.ends seed ok
  obtain ⟨l,onL,left⟩ := endpointAt seed ok.cap ok.clear h.read.1 false
  obtain ⟨a,onR,right⟩ := endpointAt seed ok.cap ok.clear h.read.1 true
  rw [limit] at left right
  have place : interiorAddr l.val a.val i.val := by
    rw [left,right]
    have w := i.property
    rw [Set.mem_Ico] at w
    exact .inl ⟨w.1,by simp [germEnd];omega⟩
  obtain ⟨z,st,q⟩ := ok.inside seed onL onR place
  obtain rfl : z = i := Subtype.ext q
  refine ⟨st,fun r => ?_⟩
  exact ((recordedAll_proof seed g e c u ok k h.toCounting).eq seed ok st h.read.1 r).trans (limit r)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
