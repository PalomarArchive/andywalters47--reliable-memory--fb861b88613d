module

public import Gacs.Paper.Uniform.Offer

/-! I → Upper.emit. Use the successful member bid's address
and old healing count only if its donor has won. The address
range derives from the bid. Keep the passive wait, adjacency
test and direction priority of the raw dormant rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def install (j : Bool) (x : Sample) :=
  if q : Seventeen.offer (Control.read x.seen) j then Control.installed x.seen j q
  else Control.germStart x.seen

theorem address_room (j : Bool) (x : Sample) (h : Seventeen.offer (Control.read x.seen) j) :
    inRange j x := by
  have t : innerAddr x.s (Control.slot x.seen j) := Control.room x.seen j h
  unfold innerAddr at t
  rw [inRange,Set.mem_Ico]
  omega

def installation (j : Bool) : Change 108 (install j) :=
  Change.guarded (install j) ((offer j).widen (k := 106)) (trial j .member) (proposedMember j)
    ((healing (some j)).widen.add (Num.lit 1)) germ.widen
    (by
      intro x h
      rw [install,dite_eq_left h,trial_eq j .member x (address_room j x h)]
      exact ⟨rfl,rfl,rfl,rfl⟩)
    (fun _ h => dite_eq_right h) (by decide)

def action (j : Bool) (x : Sample) :=
  if x.seen.center.2.death.dying = false then Control.germStart x.seen
  else if x.seen.adjacent j then
    if x.seen.center.2.passive.val = 1 then install j x else Control.waiting x.seen
  else Control.disappear x.s

def wake (j : Bool) : Change 114 (action j) :=
  Change.branch (timerIn none).dying.no.widen germ.widen
    (Change.branch (adj j).yes.widen
      (Change.branch (Num.eq (localIn none).passive.widen (Num.lit 1)) (installation j) waiting.widen)
      disappear.widen)

theorem action_eq (j : Bool) (x : Sample) (h : Seventeen.offer (Control.read x.seen) j) :
    action j x = Control.takeMember x.seen j h := by
  rw [action,Control.takeMember,install,dite_eq_left h]

def preferred : Change 120 (fun x => Control.prefer x.seen) :=
  (Change.branch (offer false).widen (wake false).widen
    (Change.branch (offer true).widen (wake true).widen other)).rename (by
      intro x
      unfold Control.prefer
      by_cases h : Seventeen.offer (Control.read x.seen) false
      · rw [ite_eq_left h,dite_eq_left h,action_eq _ _ h]
      rw [ite_eq_right h,dite_eq_right h]
      by_cases t : Seventeen.offer (Control.read x.seen) true
      · rw [ite_eq_left t,dite_eq_left t,action_eq _ _ t]
      rw [ite_eq_right t,dite_eq_right t])

/-- §14.6 checks the incoming *raw* request and old state
before a non-adjacent issuer can clear a marked obstacle. -/
def issuer (j : Bool) : Gate 78 (fun x => Control.able (x.seen.side j).2 j) :=
  let i := some j
  Gate.and (livingAt i).widen
    (Gate.and (timerIn i).dying.no.widen
      (Gate.and (d := 75) (Gate.and (d := 74) (requestIn i (!j)).on.yes.widen
          (Gate.neg (d := 72) (Num.eq (d := 69) (requestIn i (!j)).wait (Num.lit 0))))
        (Gate.or
          (Gate.and (atKind i .member).widen (headIn i).doomed.no.widen)
          (Num.le (headIn i).age.widen
            (Num.sub sizeU.widen (Num.mul (Num.lit 2) sizeQ.widen))))))

def clears : Gate 81 (fun x => Control.clears x.seen) :=
  Gate.either (fun j => Gate.and (adj j).no.widen (issuer j))

def vanished : Gate 133 (fun x => (Control.prefer x.seen).kind = .vac) :=
  let c := CellView.unpack (d := 112) (fun x => (Control.prefer x.seen).core.val) preferred.core
  let h := HeadView.unpack (d := 119) (fun x => (Control.prefer x.seen).core.val.toHead) c.head
  (Num.test h.kind (Num.lit 0) (Num.lit 1)).rename (by
    intro x
    change (if (Control.prefer x.seen).kind.strength = Kind.vac.strength then 1 else 0) = _
    by_cases t : (Control.prefer x.seen).kind = Kind.vac <;> simp [ranking.1.eq_iff,t])

def strange : Gate 74 (fun x => Control.strange x.seen) :=
  Gate.either (fun j => Gate.and (d := 71) (atKind (some j) .germ).widen (Gate.neg (d := 69) (alike j)))

/-- A non-vacant winning output is unmodified. An unmarked
latent starts a germ. A marked one waits unless cleared. -/
def dormant : Change 135 (fun x => Control.dormant x.seen) :=
  Change.branch vanished
    (Change.branch (timerIn none).dying.no.widen germ.widen
      (Change.branch clears.widen preferred.widen
        (Change.branch strange.widen germ.widen waiting.widen))) preferred.widen

end
end Gacs.Paper.Uniform.Template

