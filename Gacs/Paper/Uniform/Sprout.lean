module

public import Gacs.Paper.Uniform.Service

/-! I → Upper.emit. Compute the advertised germ branch and
competing germ claims. The R times size term is a literal
expression with a named R, not a table of outcomes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

abbrev sprout (i : Spot) (x : Sample) := (atSite i x).sprout

def nearer (i : Spot) (j : Bool) : Gate 66 (fun x => towards j (site i x)) :=
  match j with
  | false => middle.widen.le (headIn i).addr
  | true => (headIn i).addr.le middle.widen

def allowedDirection (i : Spot) (j : Bool) :
    Gate 71 (fun x => directionOK j (site i x)) :=
  Gate.or (nearer i j).widen ((distance i).le (Signed.lit delta))

set_option maxHeartbeats 1500000 in
def qualified (i : Spot) (j : Bool) :
    Gate 74 (fun x => (site i x).creating j = true ∧ canGive (atSite i x).repair (!j)) :=
  let p := Gate.and (Gate.neg (atEndCell i j))
    (Gate.and (allowedDirection i (!j)) (Gate.and (timerIn i).dying.no (watchIn i).decaying.no.widen))
  let q := Gate.and (Num.lt (Num.lit 1) ((watchIn i).depth (!j)))
    (Gate.and ((watchIn i).dying (!j)).no ((cellIn i).creating j).yes.widen).widen
  let r := Gate.and (Num.lt (watchIn i).healing (Num.lit healSpan))
    (Gate.and (atKind i .member).widen (Gate.neg (overdue i))).widen
  (Gate.and p (Gate.and q r)).rewrite (by
    intro x
    change ((¬endCell j (site i x).toHead) ∧ directionOK (!j) (site i x) ∧
        (atSite i x).death.dying = false ∧ (atSite i x).decaying = false) ∧
        (1 < ((atSite i x).depth (!j)).val ∧ (atSite i x).dying (!j) = false ∧ (site i x).creating j = true) ∧
        (atSite i x).healing.val < healSpan ∧ (site i x).kind = .member ∧
        ¬((site i x).doomed = true ∧ x.s.U - 2*x.s.Q < (site i x).age.val) ↔ _
    by_cases m : (site i x).kind = .member
    · have h : (atSite i x).kind.live := by change (site i x).kind.live; simp [m,Kind.live]
      simp only [canGive,Control.D.repair,Control.D.actor,site,legitimate,Kind.extension,
        h,ite_true,Bool.not_not] at *
      simp only [m,true_and,reduceCtorEq,false_and,or_false,exists_const] 
      tauto
    · have n : (atSite i x).repair.kind ≠ .member := m
      simp [m,canGive,n])

def intent (i : Spot) (j : Bool) : Rank 78 (fun x => (atSite i x).actor.wish j) :=
  let live : Gate 74 (fun x => (atSite i x).liveBid j) :=
    (qualified i j).rewrite (fun x => ((atSite i x).liveBid_iff j).symm)
  Rank.ite (Gate.and (Rank.eq ((watchIn i).wish j) (Rank.pure .member)).widen
    (Gate.neg live)) (Rank.pure .latent) ((watchIn i).wish j).widen

def covers (i : Spot) (j : Bool) : Gate 56 (fun x => reached j (sprout i x)) :=
  ((recIn i).ends j).eq (germEdge j).widen

def rankAt (i : Spot) : Num 61 (fun x => sizeRank (sprout i x).size.val) :=
  Num.div (d := 60) (Num.add (d := 59) (Num.binary (d := 58) 6 (by decide) (cellIn i).size.widen (Num.lit 0))
    (Num.lit 1)) (Num.lit 2)

def largerThan (i j : Spot) : Gate 64 (fun x => larger (sprout i x) (sprout j x)) :=
  Num.lt (d := 61) (rankAt i) (rankAt j)

def dwarfs (i j : Spot) : Gate 66 (fun x => dwarfed (sprout i x) (sprout j x)) :=
  Gate.and (d := 65) (Num.lt (d := 60) (Num.lit 0) (cellIn i).size.widen).widen <|
    Num.lt (d := 62) (Num.add (d := 61) (rankAt i) (Num.lit 1)) (rankAt j).widen

def countDate (i : Spot) : Num 65 (fun x => 9*(sprout i x).stageStart.val + (sprout i x).stageEnd.val) :=
  Num.add (d := 64) (Num.mul (Num.lit 9) (cellIn i).stageStart.widen) (cellIn i).stageEnd.widen

def countSpan (i : Spot) : Num 64 (fun x => 40960*(sprout i x).size.val) :=
  Num.mul (Num.lit 40960) (cellIn i).size.widen

def tenAges (i : Spot) : Num 64 (fun x => 10*(sprout i x).age.val) :=
  Num.mul (Num.lit 10) (headIn i).age.widen

/-- The target is away from its count. -/
def settledAt (i : Spot) : Gate 71 (fun x => offCount (sprout i x)) :=
  Gate.or (d := 69) (Num.le (d := 66) (Num.add (d := 65) (tenAges i).widen (countSpan i).widen).widen (countDate i).widen).widen
    (Num.le (d := 66) (Num.add (d := 65) (countDate i).widen (countSpan i).widen) (tenAges i).widen).widen

/-- The target is away from its count, or the challenger is much larger. -/
def openTo (i j : Spot) : Gate 74 (fun x => offCount (sprout i x) ∨ dwarfed (sprout i x) (sprout j x)) :=
  Gate.or (d := 72) (settledAt i).widen (dwarfs i j).widen

def privilege (i j : Spot) (k : Bool) :
    Gate 70 (fun x => privileged k (sprout i x) (sprout j x)) :=
  Gate.or (d := 68) (largerThan i j).widen
    (Gate.and (d := 67) (cellIn i).dominant.no.widen
      (Gate.and (d := 66) (cellIn j).dominant.yes.widen (Gate.neg (largerThan j i)).widen))

def contest (i j : Spot) (k : Bool) :
    Gate 80 (fun x => gLess k (sprout i x) (sprout j x)) :=
  Gate.and (atKind j .germ).widen
    (Gate.and (expandingAt j).widen
      (Gate.or (Num.lt (headIn i).kind.widen (Num.lit Kind.germ.strength))
        (Gate.and (atKind i .germ).widen
          (Gate.and (openTo i j).widen (privilege i j k).widen))))

def outwardChoice : Bit 69 (fun x => outwardAttempt (sprout none x)) :=
  Bit.ite (central none) (localIn none).dir.widen
    (Bit.ofGate (Signed.lt middle.widen (headIn none).addr.widen))

def shiftCost : Num 67 (fun x => Control.shiftCost (sprout none x)) :=
  (Num.lit (75*(p₂+1))).mul (distance none).toNat

def early : Gate 72 (fun x =>
    10*(site none x).age.val + x.s.plan.R*(site none x).size.val <
      10*(site none x).stageEnd.val + Control.shiftCost (sprout none x)) :=
  Num.lt
    (Num.add (Num.mul (Num.lit 10) (headIn none).age.widen)
      (Num.mul ratio.widen (cellIn none).size.widen))
    (Num.add (Num.mul (Num.lit 10) (cellIn none).stageEnd.widen) shiftCost.widen)

def settled : Gate 71 (fun x =>
    20*(site none x).stageStart.val + 3*(x.s.plan.R*(site none x).size.val) ≤ 20*(site none x).age.val) :=
  Num.le
    (Num.add (Num.mul (Num.lit 20) (cellIn none).stageStart.widen)
      (Num.mul (Num.lit 3) (Num.mul ratio.widen (cellIn none).size.widen)))
    (Num.mul (Num.lit 20) (headIn none).age.widen)

def germWants (j : Bool) : Gate 83 (fun x => Control.germWants (sprout none x) j) :=
  Gate.and (atKind none .germ).widen
    (Gate.and (expandingAt none).widen
      (Gate.and early.widen
        (Gate.and (Num.lt (headIn none).age.widen stopAt.widen)
          (Gate.and (Signed.lt (germEdge false).widen (headIn none).addr.widen)
            (Gate.and (Signed.lt (headIn none).addr.widen (germEdge true).widen)
              (Gate.and (Bit.eq (Bit.pure j) (localIn none).dir.widen)
                (Gate.and (Bit.eq (Bit.pure j) outwardChoice).widen
                  (Gate.and (Signed.lt (d := 68) (distance none).widen (Signed.ofNat (cellIn none).size.widen)).widen
                    (Gate.and (endHere j) settled.widen)))))))))


def challenge (j : Bool) : Gate 88 (fun x => Control.challengedHere (Control.sprouts x.seen) j) :=
  Gate.and (atKind none .germ).widen
    (Gate.and (Rank.eq (intent (some j) (!j)).widen (Rank.pure .germ))
      (Gate.and ((cellIn (some j)).creating (!j)).yes.widen
        (Gate.and (timerIn (some j)).dying.no.widen
          (Gate.and (openTo none (some j)).widen
            (Gate.and (Gate.or (d := 76) (Num.lt (d := 72)
              (Num.add (d := 71) (Num.mul (d := 65) (Num.lit 10) (headIn none).age.widen).widen shiftCost.widen)
              (Num.mul (d := 65) (Num.lit 10) (cellIn none).stageEnd.widen).widen).widen (dwarfs none (some j)).widen).widen
              (Gate.and (Gate.and (Gate.and (Num.lt (cellIn none).size.widen ((Num.lit 5).mul sizeQ).widen)
                  (Num.lt
                    (Num.add (Num.mul (Num.lit 10) (headIn (some j)).age.widen)
                      (Num.mul (Num.add ratio.widen (Num.lit 230)) (cellIn (some j)).size.widen))
                    (Num.mul (Num.lit 10) (cellIn (some j)).stageEnd.widen)))
                (Gate.neg (Signed.eq (headIn (some j)).addr.widen
                  ((headIn none).addr.add (Signed.lit (sign j))).widen)))
                (Gate.and (contest none (some j) j) (contest (some (!j)) (some j) j))))))))

def alike (j : Bool) : Gate 70 (fun x => Control.alike x.seen j) :=
  (Bit.eq (headIn none).color (localIn (some j)).raise.widen).widen

def recalls : Gate 72 (fun x => Control.recalls x.seen) :=
  Gate.or (d := 70) (atKind none .germ).widen (Gate.and (d := 69) (atKind none .latent).widen (timerIn none).dying.yes)

def hueHeld (j : Bool) : Gate 67 (fun x => Control.hueHeld x.seen.center.2 j) :=
  Gate.or (d := 65) (Num.eq (localIn none).syncWait (Num.lit 3))
    (Num.eq (localIn none).syncWait (Num.lit (if j then 2 else 1)))

def hueMark (j : Bool) : Gate 76 (fun x => Control.hueMark x.seen j) :=
  Gate.or (d := 74) (Gate.and (d := 73) (atKind (some j) .germ).widen (Gate.neg (d := 70) (alike j).widen).widen)
    (Gate.and (d := 73) (Gate.neg (d := 65) (atKind (some j) .germ)).widen
      (Gate.and (d := 72) recalls (hueHeld j).widen))

def hueMarks : Num 79 (fun x => (Control.hueMarks x.seen).val) :=
  Num.add (choose (hueMark false) (Num.lit 1) (Num.lit 0)) (choose (hueMark true) (Num.lit 2) (Num.lit 0))

def cedes (j : Bool) : Gate 81 (fun x => Control.cedes x.seen j) :=
  Gate.and (d := 80) (alike j).widen
    (Gate.or (d := 78) (adj j).yes.widen (Gate.both (d := 77) fun r => Gate.neg (d := 75) (hueMark r)))

def rival : Gate 91 (fun x => Control.rival x.seen) := Gate.either (fun j => Gate.and (challenge j) (cedes j).widen)

end
end Gacs.Paper.Uniform.Template
