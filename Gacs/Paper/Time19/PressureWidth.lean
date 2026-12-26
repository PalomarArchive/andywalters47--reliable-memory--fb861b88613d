module

public import Gacs.Paper.Time19.PressureOrbitGoal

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

variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

def marked (d : D s) := (d.ends false).val ≤ d.core.val.addr.val ∧
  d.core.val.addr.val ≤ (d.ends true).val

def tagSpan (x : Cell s) :=
  x.stageStart.val ≤ x.stageEnd.val ∧
  (x.age.val + 1 < x.stageStart.val + (x.stageEnd.val - x.stageStart.val)/10 →
    x.stageEnd.val = x.stageStart.val + s.plan.R*x.size.val) ∧ 0 < x.size.val

theorem complete : proper d ↔ tagSpan d.core.val ∧ marked d := by
  unfold proper tagSpan marked threshold
  tauto

theorem advances (old : i.center.2.kind = .germ) :
    i.center.2.core.val.age.val ≤ (ageOut i).val := by
  rw [ageOut,ite_eq_right (fun u => Kind.noConfusion (old.symm.trans u.1))]
  simp only [movement,marchStep]
  split
  · rename_i h
    rw [(Thirteen.plus_age (x:=(cells i).center) h.2.2.1).1]
    exact Nat.le_succ _
  exact le_rfl

theorem marked.positive (h : marked d) : 0 < (report d.ends).val := by
  have l := (d.ends false).property
  have r := (d.ends true).property
  rw [Set.mem_Ico] at l r
  have legal : 0 < population d.ends ∧ population d.ends ≤ 5*s.Q := by
    unfold population measureSize
    exact ⟨by have := h.1; have := h.2;omega,by omega⟩
  rw [report,dite_eq_left legal]
  change 0 < (population d.ends).toNat
  omega

theorem keepSize
    (done : threshold i.center.2 ≤ i.center.2.core.val.age.val+1) :
    sizeStep i (ageOut i) = i.center.2.core.val.size := by
  unfold sizeStep
  dsimp only
  apply ite_eq_right
  rintro ⟨_,jump,h⟩
  change (ageOut i).val+1 = threshold i.center.2 at h
  change (ageOut i).val = i.center.2.core.val.age.val + 1 at jump
  omega
theorem proper.beyond (h : proper d) (active : gGrowing d.core.val) :
    threshold d ≤ d.core.val.age.val + 1 := by
  by_contra! brief
  have right := h.2.1 brief
  have b := active.1
  unfold threshold at brief
  rw [right,Nat.add_sub_cancel_left] at brief
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
