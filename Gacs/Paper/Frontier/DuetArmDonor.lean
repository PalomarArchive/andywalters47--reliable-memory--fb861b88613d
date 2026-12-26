module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetSafeIssuer

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}

open Stage Cradle.Splice Ridge
variable {D : Bool} {s : Level} {i : Address j.s}


variable {w : Input (Control.S s)} {z : Control.D s}

theorem growthInherits (act : Follows w z) (prior : w.center.2.kind.live)
    (new : z.kind = .growth D) :
    z.core.val.doomed = w.center.2.core.val.doomed := by
  have live : z.kind.live := by simp [new,Kind.live]
  have out : z.kind ≠ .member := by simp [new]
  have old := (arm_motion act prior live out).2.1
  have cut := (arm_motion act prior live out).1
  have off : w.center.2.kind ≠ .member := fun eq => out (old.symm.trans eq)
  have eq := (act.survivor prior live).2.resolve_right (fun h => cut h.1)
  have head := act.head live.1
  rw [eq.2] at head
  have same : z.core.val.doomed = (liveCore w).val.doomed := congrArg Head.doomed head
  have miss (b : Bool) : ¬grantsBit w doomTrack b := fun h => off h.1.2.1
  have skip : ¬Control.decision w := fun h => off h.2.2
  rw [same]
  simp [liveCore,skip,headDoom_eq w (fun h => off h.1),keepDoom,fieldBit,miss,doomTrack]
  exact fun _ => rfl

theorem armDonor (act : Follows w z) (prior : w.center.2.kind = .latent)
    (new : z.kind = .growth D) :
    let y := (w.side (!D)).2
    w.adjacent (!D) ∧ y.kind.live ∧ y.kind ≠ .germ ∧
    y.repair.addr.val = z.repair.addr.val+sign (!D) ∧
    y.wish D = .growth D ∧ y.core.val.growing D = true ∧
    growAt s < y.repair.age.val ∧ z.core.val.doomed = y.core.val.doomed := by
  have live : z.kind.live := by simp [new,Kind.live]
  have ng : z.kind ≠ .germ := by simp [new]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,take⟩ := rule.2.2.resolve_left (fun h => by simp [new] at h)
  rw [new] at tag
  cases m
  · simp [Fourteen.ext] at tag
  have same : b = !D := by
    have r : D = !b := Kind.growth.inj tag
    rw [r,Bool.not_not]
  subst b
  have request := rule.2.1
  have chosen := take.2
  simp only [Bool.not_not,ite_true] at request chosen
  have addr : z.repair.addr = k := congrArg (fun v : Cell s => v.addr) eq
  rw [new] at request
  let y := (w.side (!D)).2
  have raw := (y.other_bid D (.growth D) (by simp) (by simp)).mp request
  refine ⟨((animate_iff _ _).mp read).2.2,ok.2.1,
    fun h => ng (ok.2.2.1.mpr h),?_,raw,chosen.2,chosen.1.1,?_⟩
  · rw [addr]
    exact pos
  have saved := congrArg (fun v : Cell s => v.doomed) eq
  exact saved.trans (Fourteen.animate_other _ _ (by simp [new]))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

