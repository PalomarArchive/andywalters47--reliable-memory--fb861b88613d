module

public import Gacs.Paper.Uniform.Extensions
public import Gacs.Paper.Uniform.FieldDepth

/-! I → Upper.emit. Execute both donor directions, the old
depth and healing exclusions, the present-target competition
and the decision between continuing, retiring and finishing. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def donor (i : Spot) (j : Bool) :
    Gate 89 (fun x => canGive (atSite i x).repair j) :=
  Gate.and (atKind i .member).widen
    (Gate.and (Gate.neg (appropriate i (!j)).widen)
      (Gate.and (allowedDirection i j).widen
        (Gate.and (Num.lt (healing i).widen (Num.lit healSpan))
          (Gate.and (watchIn i).decaying.no.widen
            (Gate.and (Gate.neg (overdue i).widen)
              (Gate.and (timerIn i).dying.no.widen
                (Gate.and (Num.lt (Num.lit 1) ((watchIn i).depth j).widen)
                  ((watchIn i).dying j).no.widen)))))))

/-- The cell beyond the recipient still leaves with a full run of marks behind it. -/
def blocked (j : Bool) : Gate 86 (fun x => barred (Control.read x.seen) j) :=
  let late : Gate 79 (fun x => x.s.U < (site (some (!j)) x).age.val + 50) :=
    Num.lt sizeU.widen (Num.add (headIn (some (!j))).age.widen (Num.lit 50))
  let place : Gate 77 (fun x => (site (some j) x).addr.val = (site (some (!j)) x).addr.val + 2*sign j) :=
    let one : Signed 64 (fun x => (site (some j) x).addr.val) := (headIn (some j)).addr.widen
    let two : Signed 64 (fun x => (site (some (!j)) x).addr.val + 2*sign j) :=
      ((headIn (some (!j))).addr.add (Signed.lit (2*sign j))).widen
    Num.widen (d:=69) (one.eq two)
  let run : Gate 77 (fun x => ((x.seen.side (!j)).2.doomDepth (!j)).val = healSpan) :=
    (Num.eq (Protected.seen none (some (!j)) (!j)) (Num.lit healSpan)).widen
  Gate.and (d:=85) (adj j).yes.widen (Gate.and (d:=84) (adj (!j)).yes.widen
    (Gate.and (d:=83) (atKind (some j) .member).widen (Gate.and (d:=82) (atKind (some (!j)) .member).widen
      (Gate.and (d:=81) (headIn (some (!j))).doomed.yes.widen (Num.widen (d:=80) (Gate.and (d:=79) late
        (Gate.and (d:=78) (nearer (some (!j)) j).widen (Gate.and (d:=77) place run))))))))

def offer (j : Bool) : Gate 90 (fun x => Seventeen.offer (Control.read x.seen) j) :=
  Gate.and (d:=89) (donor (some j) j)
    (Gate.and (d:=88) (Rank.eq (intended j).widen (Rank.pure .member))
      (Gate.and (d:=87) (weaker j) (Gate.neg (blocked j))))

/-- An arm cell waits for the arm cell outside it. -/
def armCut : Gate 88 (fun x => Control.armCut x.seen) :=
  (Gate.both (fun j => Gate.implies (d := 78) (atKind none (.growth j)).widen
    (Gate.implies (d := 75) (adj j).yes.widen
      (Gate.implies (d := 72) (atKind (some j) (.growth j)).widen
        (Gate.implies (d := 69) (Signed.eq (d := 64) (headIn (some j)).addr.widen
          ((headIn none).addr.add (Signed.lit (sign j))).widen).widen
            (timeCut (some j)).widen).widen).widen).widen)).widen

def tooEarly : Gate 88 (fun x => Control.early x.seen) :=
  Gate.and (Gate.either (fun j => atKind none (.growth j))).widen
    (Num.le (headIn none).age.widen growAt.widen)
def armWait : Gate 92 (fun x => Control.armWait x.seen) :=
  Gate.or (Gate.and (timeCut none).widen (Gate.neg armCut)) tooEarly.widen

def contact : Gate 95 (fun x => Control.contact x.seen) :=
  Gate.or (timeCut none).widen (Num.lt remaining.widen (Num.lit 264))

def pressure : Gate 96 (fun x => Control.pressure x.seen) :=
  Gate.and (Gate.neg (atKind none .member).widen)
    (Gate.or (d := 93) (Gate.either offer).widen armWait.widen)

def channel : Gate 68 (fun x => Control.channel x.seen.center.2.kind) :=
  Gate.either (fun j => atKind none (.channel j))

def lateStock : Gate 84 (fun x => x.seen.center.2.late) :=
  Gate.and (livingAt none).widen
    (Gate.and (Gate.neg (atKind none .member).widen)
      (Gate.and (Num.lt compute.widen (headIn none).age.widen)
        (Gate.and (Num.lt stopAt.widen (headIn none).age.widen)
          (Num.le (Num.sub sizeU.widen (Num.lit 1))
            (Num.add (headIn none).age.widen (Num.mul (Num.lit 12000) sizeQ.widen))))))

def expired : Gate 85 (fun x => x.seen.center.2.expired) :=
  Gate.and lateStock (Num.eq (recIn none).residence.widen residenceCap.widen)

def charged : Gate 115 (fun x => Control.charged x.seen) :=
  Gate.or pressure.widen
    (Gate.or rival.widen
      (Gate.or purge.widen
        (Gate.or marksKill.widen
          (Gate.or plantPressure.widen
            (Gate.or (Gate.and channel.widen contact.widen) expired.widen)))))

/-- A continued member must actually be able to cross a
paired member on each adjacent side without breaking the
clock relation. Use the two orientations in Control.safeCut. -/
def crossingReady (j : Bool) :
    Gate 72 (fun x => Control.acceptsCut (site none x) (site (some j) x)) :=
  Gate.or (Gate.and (aheadOf (some j) none)
    (Num.eq (headIn (some j)).age.widen (Num.lit 0)))
    (Gate.and (aheadOf none (some j)) (timeCut (some j)).widen)

def safeCut : Gate 95 (fun x => Control.safeCut x.seen) :=
  Gate.implies (atKind none .member).widen
    (Gate.implies (headIn none).doomed.no.widen
      (Gate.both (fun j => Gate.implies (adj j).yes.widen
        (Gate.implies (atKind (some j) .member).widen
          (Gate.implies (sib (now none) (now (some j)) j) (crossingReady j).widen)))))

/-- Continue paying from the existing March counter on an
unfrozen, undoomed and synchronized Member at the cut. -/
def paidCut : Gate 99 (fun x => Control.paidCut x.seen) :=
  Gate.and (timeCut none).widen
    (Gate.and (atKind none .member).widen
      (Gate.and (headIn none).doomed.no.widen
        (Gate.and (Signed.eq (cellIn none).frozen.widen (Signed.lit 0)) safeCut)))

def cleared : Gate 69 (fun x => x.seen.center.2.kind = .member →
    (site none x).doomed = false → x.seen.center.2.marchWait.val = 1) :=
  Gate.implies (atKind none .member).widen
    (Gate.implies (headIn none).doomed.no.widen
      (Num.eq (localIn none).marchWait (Num.lit 1)))

def midwayTest : Gate 80 (fun x => Control.midway x.s (site none x).addr.val) :=
  let here : Signed 64 (fun x => (site none x).addr.val) := (headIn none).addr.widen
  let top : Signed 64 (fun x => center x.s + 400) := (middle.add (Signed.lit 400)).widen
  let side : Gate 75 (fun x => (site none x).addr.val = center x.s + 400) :=
    Num.widen (d:=69) (here.eq top)
  let large : Gate 75 (fun x => 1000 ≤ x.s.Q) :=
    (Num.le (d:=11) (Num.lit 1000) sizeQ.widen).widen
  let far : Gate 78 (fun x => 1000 ≤ x.s.Q ∧ (site none x).addr.val = center x.s + 400) :=
    (Gate.and large side).widen
  Gate.or (d:=78) (Num.widen (d:=69) (here.eq middle.widen)) far

def leavesAt (j : Bool) : Gate 82 (fun x =>
    (x.seen.adjacent j = true ∧ Matched (site none x) (site (some j) x) j ∧
      (site (some j) x).age.val = 0) ∧ ahead (site (some j) x) (site none x) ∧
      (x.seen.center.2.doomDepth (!j)).val = healSpan) :=
  let near : Gate 80 (fun x => x.seen.adjacent j = true ∧
      Matched (site none x) (site (some j) x) j ∧ (site (some j) x).age.val = 0) :=
    (Gate.and (d:=76) (adj j).yes.widen (Gate.and (d:=75) (matched j).widen
      (Num.eq (headIn (some j)).age.widen (Num.lit 0)))).widen
  let run : Gate 79 (fun x => (x.seen.center.2.doomDepth (!j)).val = healSpan) :=
    (Num.eq (Protected.seen none none (!j)) (Num.lit healSpan)).widen
  Num.widen (d:=81) (Gate.and near (Gate.and (d:=79) (aheadOf (some j) none).widen run))

def expelled : Gate 90 (fun x => Control.expelled x.seen) :=
  Gate.and (atKind none .member).widen
    (Gate.and (headIn none).doomed.yes.widen (Gate.and midwayTest.widen
      (Num.widen (Gate.either leavesAt))))

def ending : Gate 115 (fun x => Control.ending x.seen) :=
  Gate.and (timeCut none).widen
    (Gate.and (Gate.neg pressure.widen)
      (Gate.and (Gate.neg channel.widen)
        (Gate.and (Gate.or (Signed.eq (cellIn none).frozen.widen (Signed.lit 0)) expelled.widen)
          (Gate.and safeCut.widen (Gate.and cleared.widen
            (Gate.implies (atKind none .member).widen
              (Gate.implies (headIn none).doomed.yes.widen
                (Gate.or (central none).widen expelled.widen))))))))

/-- The back link is tested even when a modular end cell
is the first extension. Factor out that common wire. -/
def armLink (j : Bool) : Gate 86 (fun x => armSupport (Control.front x.seen) j) :=
  let edge : Gate 85 (fun x => ¬endCell (!j) (site none x).toHead ∨
      firstOuter (Control.front x.seen).center j) :=
    Gate.or (Gate.neg (atEndCell none (!j)).widen) (firstArm none j).widen
  (Gate.and (pairAt (!j)) edge).rewrite (by
    intro x
    constructor
    · rintro ⟨p,q|q⟩
      · exact .inl ⟨p,q⟩
      exact .inr ⟨q,p⟩
    · rintro (⟨p,q⟩|⟨q,p⟩)
      · exact ⟨p,.inl q⟩
      exact ⟨p,.inr q⟩)

def channelStop (j : Bool) : Gate 67 (fun x => channelLimit (Control.front x.seen).center j) :=
  let z : Signed 4 (fun x => if j then 2*(x.s.Q:ℤ)-2 else -(x.s.Q:ℤ)+1) :=
    match j with
    | true => ((Signed.lit 2).mul (Signed.ofNat sizeQ)).sub (Signed.lit 2)
    | false => ((Signed.ofNat sizeQ).flip.add (Signed.lit 1)).widen
  (headIn none).addr.eq z.widen

def advancing (j g : Bool) : Gate 87 (fun x => Fourteen.canOffer (Control.front x.seen) j g) :=
  Gate.and (armLink j)
    (Gate.and (Gate.or
      (Gate.and (armAt none j).widen
        (Gate.and (Gate.neg (atEndCell none j).widen) (atKind none (Fourteen.ext g j)).widen))
      (Gate.and (Signed.eq (headIn none).addr.widen (endPos j).widen) (atKind none .member).widen))
      (Gate.implies (Gate.pure (g = false)) (Gate.neg (channelStop j).widen)))

def extending (j : Bool) : Gate 89 (fun x => Control.extending x.seen j) :=
  Gate.and (Gate.neg (atKind none .germ).widen)
    (Gate.and (extensionAt none).widen (advancing j false))

def growingTo (j : Bool) : Gate 89 (fun x => Control.growingTo x.seen j) :=
  (Gate.and (windowAt none).widen
    (Gate.and ((cellIn none).growing j).yes.widen (advancing j true))).rewrite
    (by intro x; exact and_assoc)

def nearEnd : Gate 69 (fun x => (x.seen.center.2.core.val.addr.val ≤ 22 ∨
    (x.s.Q:ℤ) ≤ x.seen.center.2.core.val.addr.val+23)) :=
  Gate.or (Signed.le (headIn none).addr.widen (Signed.lit 22))
    (Signed.le (Signed.ofNat sizeQ).widen ((headIn none).addr.add (Signed.lit 23)))

def scored : Gate 72 (fun x => Control.edgeCredit x.seen) :=
  (Gate.or (Gate.neg nearEnd) (Num.le (Num.lit 38) (recIn none).residence.widen)).rewrite
    (fun _ => or_iff_not_imp_left.trans (by rw [not_not];rfl))

def announces (j : Bool) : Gate 91 (fun x => Control.announces x.seen j) :=
  Gate.and (Gate.and (exposedAt j).widen (donor none (!j)))
    (Gate.and (Num.lt (Num.lit delta) ((watchIn none).depth (!j)).widen) scored.widen)

def wish (j : Bool) : Rank 97 (fun x => Control.wishStep x.seen j) :=
  Rank.ite (announces j).widen (Rank.pure .member)
    (Rank.ite (germWants j).widen (Rank.pure .germ)
      (Rank.ite (growingTo j).widen (Rank.pure (.growth j))
        (Rank.ite (extending j) (Rank.pure (.channel j)) (Rank.pure .latent))))

end
end Gacs.Paper.Uniform.Template
