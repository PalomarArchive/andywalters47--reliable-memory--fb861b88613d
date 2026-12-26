module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmChargeGoal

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


variable {z : Control.D s} {w : Input (Control.S s)} {l : ℤ}

theorem chargeRoom (h : funded s) :
    s.compute + 300*s.Q + 3 < growAt s := by
  have Q := (stages s).1
  have fit := h.fit.1
  have low := Nat.mul_le_mul_right s.Q
    ((show 610 ≤ 2*(shrinkAges+expandAges) by decide).trans h)
  unfold Level.process at fit
  omega

theorem armBorn (call : Follows w z) (old : w.center.2.kind = .latent)
    (now : z.kind = .growth D ∨ z.kind = .channel D)
    (room : z.kind = .channel D → 1 ≤ leftward s D l) : TariffAt s D l z := by
  have live : z.kind.live := by rcases now with h|h <;> rw [h] <;> exact ⟨by simp,by simp⟩
  have ng : z.kind ≠ .germ := by rcases now with h|h <;> simp [h]
  have out : z.kind ≠ .member := by rcases now with h|h <;> simp [h]
  obtain ⟨b,c,k,rule,_,_,_,_,eq⟩ := call.nongerm old live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  obtain ⟨m,e,take⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  have age : z.repair.age.val = ((Control.front w).side b).age.val :=
    by rw [eq];rfl
  have bill : Fourteen.left z.death ≤ 265 := (Fourteen.range z.death (by decide)).2
  have kind := zz.trans e
  cases m
  · have u := take.2.2
    rw [Bool.not_not] at u
    exact ⟨by simp [kind,Fourteen.ext],fun k => by have := room k;omega⟩
  have u := take.2.1.1
  rw [Bool.not_not,← age] at u
  exact ⟨fun _ => u,by simp [kind,Fourteen.ext]⟩

theorem armCeiling (call : Follows w z) (old : w.center.2.kind.live)
    (live : z.kind.live) (out : z.kind ≠ .member) :
    z.repair.age.val ≤ w.center.2.repair.age.val + 1 := by
  have age := (arm_motion call old live out).2.2.2
  rw [← age,movement,marchStep]
  split
  · rename_i m
    rw [(plus_age m.2.2.1).1]
    exact le_rfl
  exact Nat.le_succ _

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

