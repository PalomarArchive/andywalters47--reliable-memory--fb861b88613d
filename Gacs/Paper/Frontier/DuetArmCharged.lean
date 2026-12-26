module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmSide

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


theorem armStep (past : Toll (g:=g) j o q)
    (inside : innerAddr j.s i.val)
    (raw : (col j (axis j o) i.val t).repair.addr.val = i.val+sign D*j.s.Q)
    (on : j.present (Pressure.body j (axis j o) i.val) q)
    (act : Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val t))
    (kind : (col j (axis j o) i.val t).kind = .growth D ∨
      (col j (axis j o) i.val t).kind = .channel D) :
    TariffAt j.s D i.val (col j (axis j o) i.val t) := by
  let w := atCol j (axis j o) i.val q
  let y := col j (axis j o) i.val q
  let z := col j (axis j o) i.val t
  by_cases silent : w.center.2.kind = .latent
  · exact armBorn act silent kind (fun k => (channelSpace k raw inside).1)
  have active : w.center.2.kind.live :=
    ⟨((Assembly.receiver.design g).present _ _).mp on,silent⟩
  have live : z.kind.live := by
    change z.kind = _ ∨ z.kind = _ at kind
    rcases kind with h|h <;> rw [h] <;> exact ⟨by simp,by simp⟩
  have off : z.kind ≠ .member := by
    change z.kind = _ ∨ z.kind = _ at kind
    rcases kind with h|h <;> simp [h]
  obtain ⟨same,loc,young⟩ := arm_forward act active live off
  have pos : y.repair.addr.val = i.val+sign D*j.s.Q := (congrArg Subtype.val loc).trans raw
  have prev := past i inside D pos
  refine ⟨fun k => (prev.1 (same.trans k)).trans_le young,?_⟩
  intro k
  have before : y.kind = .channel D := same.trans k
  have cost : y.repair.age.val + Fourteen.left y.death ≤
      j.s.compute + 300*leftward j.s D i.val := prev.2 before
  have step : z.repair.age.val ≤ y.repair.age.val+1 := armCeiling act active live off
  have left : Fourteen.left z.death ≤ 265 := (Fourteen.range z.death (by decide)).2
  obtain ⟨gap,bound,_⟩ := channelSpace (s:=j.s) before pos inside
  change z.repair.age.val + Fourteen.left z.death ≤ _
  by_cases late : j.s.compute < y.repair.age.val
  case neg => omega
  have room := chargeRoom (Sprout.funds j)
  have young : y.repair.age.val + 1 < growAt j.s := by omega
  rcases spendOrLink act before k late (Nat.lt_of_succ_lt young) with pay|link
  · change Fourteen.left y.death = Fourteen.left z.death + 1 at pay
    omega
  have dist : y.repair.age.val+266 ≤ j.s.compute + 300*leftward j.s D i.val :=
    billAlong past (i:=i) inside pos before young link
  omega

theorem armCharge : ArmCharge := by
  intro g j o t start dry
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m →
      v ≤ t → Toll (g:=g) j o v from this _ t rfl le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i inside D raw
    by_cases active : (col j (axis j o) i.val v).kind = .growth D ∨
        (col j (axis j o) i.val v).kind = .channel D
    case neg => exact ⟨fun k => (active (.inl k)).elim,fun k => (active (.inr k)).elim⟩
    have live : (col j (axis j o) i.val v).kind.live := by
      rcases active with h|h <;> rw [h] <;> exact ⟨by simp,by simp⟩
    obtain ⟨q,_,older,lag,_,_,_,on,act⟩ := priorPaid start dry paid (i:=i)
      ⟨(by exact (by decide : (-1:ℤ) ≤ 0).trans inside.1),inside.2.le⟩ live
    have early : q ≤ v := le_self_add.trans lag
    exact armStep (ih _ (older.trans_eq date) q rfl (early.trans paid)) (i:=i) inside raw on act active

#print axioms armCharge

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

