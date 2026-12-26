module

public import Gacs.Paper.Time19.PressureGenuineJam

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

theorem activeList {z : ℤ} :
    z ∈ liveIndices e c b ↔ ∃ i : Address e.j.s, i.val = z ∧ stands e c i b := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  rintro ⟨i,rfl,live⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr i.property,i,rfl,live⟩

theorem counted (i : Address e.j.s) : i.val ∈ liveIndices e c b ↔ stands e c i b := by
  rw [activeList]
  refine ⟨?_,fun w => ⟨i,rfl,w⟩⟩
  rintro ⟨k,eq,old⟩
  exact (show k = i from Subtype.ext eq) ▸ old

theorem Ordered.bigger (ok : Ordered e c b) (seed : Seeded) (before : t ≤ b) :
    liveIndices e c t ⊆ liveIndices e c b := by
  intro z h
  obtain ⟨i,rfl,old⟩ := activeList.mp h
  exact (counted i).mpr (ok.clear.stay seed ok.cap old before le_rfl)

theorem Ordered.added (ok : Ordered e c b) (seed : Seeded) (before : t ≤ b)
    (st : stands e c i b) (absent : ¬stands e c i t) :
    (liveIndices e c t).card < (liveIndices e c b).card := by
  apply Finset.card_lt_card
  exact ⟨ok.bigger seed before,fun h => absent ((counted i).mp (h ((counted i).mpr st)))⟩

theorem Ordered.room (ok : Ordered e c b) (seed : Seeded) (st : stands e c i b) :
    drift e.j.s i < (liveIndices e c b).card := by
  let x := center e.j.s
  have all : Finset.Icc (min i.val x) (max i.val x) ⊆ liveIndices e c b := by
    intro z h
    have range := Finset.mem_Icc.mp h
    have inside : interiorAddr i.val x z := by unfold interiorAddr;omega
    obtain ⟨j,w,eq⟩ := ok.cover seed st inside
    exact activeList.mpr ⟨j,eq,w⟩
  apply lt_of_lt_of_le _ (Finset.card_le_card all)
  rw [Int.card_Icc]
  change |i.val-x|.toNat < _
  rw [abs_eq_max_neg]
  omega

theorem Ordered.few (ok : Ordered e c b) (seed : Seeded) (mid : k.val = center e.j.s) :
    (liveIndices e c b).card ≤ 2*sizeAt e c k b+1 := by
  let x := center e.j.s
  let m := sizeAt e c k b
  have cover : liveIndices e c b ⊆ Finset.Icc (x-m) (x+(m:ℤ)) := by
    intro z h
    obtain ⟨j,rfl,live⟩ := activeList.mp h
    have bound : |j.val-x|.toNat ≤ m := ok.bound seed mid live
    rw [abs_eq_max_neg] at bound
    rw [Finset.mem_Icc]
    omega
  apply (Finset.card_le_card cover).trans
  rw [Int.card_Icc]
  unfold m
  omega

theorem effort.base (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (mid : k.val = center e.j.s) (core : stands e c k u) (before : u ≤ b) :
    p₁*datedAge e c k u ≤ effort e c i b := by
  obtain ⟨z,place,_,_,hi⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) st
  obtain rfl : z = k := Subtype.ext (place.trans mid.symm)
  have old := agesForward seed ok.cap ok.clear core before
  have range := ok.room seed st
  unfold effort
  simp only [show p₁ = 132 by rfl]
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
