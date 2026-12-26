module

public import Gacs.Paper.Frontier.DuetSettleWindow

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

variable {z : Control.D s} {w : Input (Control.S s)}

theorem offeredLive (act : Follows w z) (on : z.kind.live) (msg : z.wish D = .growth D) :
    w.center.2.kind.live := by
  have out : wishStep w D = .growth D := by
    obtain ⟨e,rfl⟩ := act.on on.1
    unfold put at msg
    split at msg <;> exact msg
  have send : growingTo w D := by
    unfold wishStep at out
    split_ifs at out
    simp_all only
  have k := send.2.2.2.2.1
  change (w.center.2.kind.extension D ∧ _) ∨ (_ ∧ w.center.2.kind = .member) at k
  rcases k with ⟨h|h,_⟩ | ⟨_,h⟩ <;> simp [h,Kind.live]

theorem issuerSafe (act : Follows w z) (member : z.kind = .member)
    (bit : z.core.val.growing D = true) (ad : z.wish D = .growth D) :
    z.core.val.doomed = false := by
  have live : z.kind.live := by simp [member,Kind.live]
  have old := offeredLive act live ad
  have flag : (change w).core.val.growing D = true := by
    obtain ⟨e,rfl⟩ := act.on live.1
    rw [put_core] at bit
    exact bit
  have doom : z.core.val.doomed = (change w).core.val.doomed :=
    congrArg Head.doomed (act.head live.1)
  rw [doom]
  have kind := act.kind.symm.trans member
  rcases (act.survivor old live).2 with ⟨_,eq⟩|⟨_,_,eq⟩
  · rw [eq] at flag kind ⊢
    change w.center.2.kind = .member at kind
    change (liveCore w).val.doomed = false
    change (liveCore w).val.growing D = true at flag
    by_cases d : Control.decision w
    · simp [liveCore,d] at flag ⊢
      exact flag.1
    simp [liveCore,d,kind] at flag ⊢
    exact headDoom_false w flag.1
  rw [eq] at flag
  exact Bool.noConfusion (show false = true from flag)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

