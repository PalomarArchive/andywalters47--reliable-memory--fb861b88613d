module

public import Gacs.Paper.Uniform.PulseControl

/-! I → Upper.emit. The shared timing and protection tests for
healing, delayed release, the two death counts and Purge. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def healing (i : Spot) : Num 70 (fun x => (atSite i x).repair.healing.val) :=
  (choose (livingAt i).widen (watchIn i).healing (Num.lit 0)).rename (by
    intro x
    change (if (site i x).kind.live then (atSite i x).healing.val else 0) =
      (if (site i x).kind.live then (atSite i x).healing else (0 : Reach)).val
    split <;> rfl)

def overdue (i : Spot) : Gate 66 (fun x =>
    (site i x).doomed = true ∧ x.s.U - 2*x.s.Q < (site i x).age.val) :=
  Gate.and (headIn i).doomed.yes.widen
    (Num.lt (sizeU.widen.sub ((Num.lit 2).mul sizeQ)).widen (headIn i).age)

def exhausted : Gate 77 (fun x => Gap15.exhausted (Control.read x.seen).center) :=
  Gate.and (atKind none .member).widen
    (Gate.or ((healing none).eq (Num.lit healSpan)) (overdue none).widen)

def openEdge : Gate 90 (fun x => anyExposed (Control.read x.seen)) :=
  Gate.either exposedAt

def outerPort (j : Bool) : Gate 72 (fun x => Fourteen.endPort (Control.read x.seen).center j) :=
  memberEnd none j

def reaches : Gate 76 (fun x => Fourteen.higher (Control.read x.seen)) :=
  Gate.either (fun j => Gate.and (Gate.neg (outerPort j)) ((healing none).lt (healing (some j))))

/-- The same port test, on a neighbor that is not dying. -/
def reachesLive : Gate 78 (fun x => Gap15.higherLive (Control.read x.seen)) :=
  Gate.either (fun j => Gate.and (Gate.neg (outerPort j)).widen
    (Gate.and ((healing none).lt (healing (some j))).widen (timerIn (some j)).dying.no.widen))

/-- The actual fast-branch eligibility, using the stored timer on the same read. -/
def quickMarkTest : Gate 86 (fun x =>
    Gap15.quickMark (Control.read x.seen) x.seen.center.2.markWait) :=
  Gate.and reachesLive.widen
    (Gate.or (Num.lt (Num.lit 0) (healing none).widen)
      (Num.le (localIn none).markWait.widen (Num.lit 1650000)))

def unsettledTest : Gate 92 (fun x =>
    Gap15.slowMark (Control.read x.seen) x.seen.center.2.markWait) :=
  Gate.or openEdge.widen (Gate.and reaches.widen (Gate.neg quickMarkTest)).widen

def releaseTest : Gate 92 (fun x =>
    ¬anyExposed (Control.read x.seen) ∧ ¬Fourteen.higher (Control.read x.seen)) :=
  Gate.and (Gate.neg openEdge) (Gate.neg reaches.widen)

def released : Bit 97 (fun x =>
    (waitStep (decide (¬anyExposed (Control.read x.seen) ∧ ¬Fourteen.higher (Control.read x.seen)))
      x.seen.center.2.release).1) :=
  fires (fun x => x.seen.center.2.release) (Bit.ofGate releaseTest)
    (localIn none).release.widen

def controlHealing : Num 99 (fun x => (Control.controlStep x.seen).1.val) :=
  (choose released.yes (Num.lit 0) (healing none).widen).rename
    (by intro x; simp only [Control.controlStep,Control.service]; split <;> rfl)

def releaseWait : Num 98 (fun x => (Control.controlStep x.seen).2.2.2.val) :=
  tick (fun x => x.seen.center.2.release) (Bit.ofGate releaseTest)
    (localIn none).release.widen

def markWait : Num 98 (fun x => (Control.controlStep x.seen).2.2.1.val) :=
  tick (fun x => x.seen.center.2.markWait) (Bit.ofGate unsettledTest)
    (localIn none).markWait.widen

def decay : Bit 103 (fun x => (Control.controlStep x.seen).2.1) :=
  let spend := fires (fun x => x.seen.center.2.markWait) (Bit.ofGate unsettledTest)
    (localIn none).markWait.widen
  Bit.ite unsettledTest.widen
    (Bit.or (watchIn none).decaying.widen (Bit.or spend (Bit.ofGate exhausted.widen)))
    (Bit.ofGate reaches.widen)

def marksKill : Gate 91 (fun x => Control.marksKill x.seen) :=
  Gate.and (watchIn none).decaying.yes.widen (Gate.either bareAt)

def nextGerm (j : Bool) : Gate 77 (fun x => Control.alignedGerm x.seen j) :=
  Gate.and (d := 76) (adj j).yes.widen
    (Gate.and (d := 75) (atKind (some j) .germ).widen
      (Signed.eq (d := 70) (headIn (some j)).addr.widen ((headIn none).addr.add (Signed.lit (sign j))).widen))

abbrev sprout₀ (x : Sample) := (atSite none x).sprout

/-- The record names the cell itself: this is the end of the arm. -/
def endHere (j : Bool) : Gate 73 (fun x => (sprout₀ x).ends j = (sprout₀ x).addr) :=
  let e : Gate 73 (fun x => ((sprout₀ x).ends j).val = (sprout₀ x).addr.val) :=
    Signed.eq (d := 68) ((recIn none).ends j).widen (headIn none).addr.widen
  Gate.rewrite e (fun x => Subtype.ext_iff.symm)

def goesOn (j : Bool) : Gate 81 (fun x => x.seen.center.2.ends j ≠ (Control.cells x.seen).center.addr) :=
  let n : Gate 74 (fun x => ¬(sprout₀ x).ends j = (sprout₀ x).addr) := Gate.neg (endHere j)
  n.widen

def alone (j : Bool) : Gate 81 (fun x => ¬Control.alignedGerm x.seen j) :=
  let n : Gate 78 (fun x => ¬Control.alignedGerm x.seen j) := Gate.neg (nextGerm j)
  n.widen

def severed (j : Bool) : Gate 84 (fun x => Control.severed x.seen j) :=
  Gate.and (d := 83) (atKind none .germ).widen
    (Gate.and (d := 82) (Num.lt (headIn none).age stopAt.widen).widen
      (Gate.and (d := 81) (goesOn j) (alone j)))

def purge : Gate 90 (fun x => Control.purgeHere x.seen) :=
  Gate.either (fun j =>
    Gate.and (Gate.neg (holdsEdge j))
      (Gate.and (Gate.or (d := 84) (Gate.neg (sheltered none j).widen) (severed j))
        (Gate.or (Num.le ((watchIn none).depth (!j)).widen (Num.lit delta))
          (Gate.or (Gate.neg (atKind none .member).widen) (overdue none).widen))))

def remaining : Num 77 (fun x => Fourteen.left x.seen.center.2.death) :=
  let t := timerIn none
  Num.add (choose t.dying.yes.widen (Num.lit 0) (Num.lit p₁))
    (choose (Num.eq t.wait.widen (Num.lit 0)) (Num.lit (p₁+1)) t.wait.widen)

def slowDelay : Num 82 (fun x => x.seen.center.2.slow.wait.val) :=
  (localIn none).slowWait.widen.max remaining

def slow : Num 97 (fun x => (Control.slowStep x.seen).val) :=
  tick (fun x => x.seen.center.2.slow.wait) (Bit.ofGate marksKill) slowDelay.widen

end
end Gacs.Paper.Uniform.Template
