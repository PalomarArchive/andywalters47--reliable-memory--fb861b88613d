module

public import Gacs.Paper.Uniform.Face

/-! I → Upper.emit. Finish the one-read simultaneous write,
preserving all four bits offered by a supplied decision expression
on occupied output. The expression must read the same old triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen Frontier
open scoped Classical Control
noncomputable section

abbrev planned (x : Sample) := Control.assembled x.seen (edit x)

def newWait {n d : ℕ} {r : Sample → Counter n} {p : Sample → Prop} [DecidablePred p]
    (g : Gate (d+1) p) (u : Num (d+1) (fun x => (r x).val)) :
    Num (d+3) (fun x => (if p x then r x else loaded n).val) :=
  (choose g u (Num.lit n)).rename (fun x => (apply_ite Fin.val (p x) (r x) (loaded n)).symm)

def active : Gate 156 (fun x => (edit x).kind = .latent ∨ x.seen.center.2.kind.live) :=
  Gate.or (Rank.eq chosenHead.kind (Rank.pure .latent)) (livingAt none).widen

def plant (j g : Bool) : Num 158 (fun x => ((planned x).growWait j g).val) :=
  (choose active (growthClock j g).widen (Num.lit Gap15.growDelay)).rename (by
    intro x; simp only [planned,Control.assembled]; split_ifs <;> rfl)

def germTurnAt (i : Spot) : Gate 66 (fun x => (site i x).age.val = x.s.U-2) :=
  Num.eq (headIn i).age (Num.sub sizeU.widen (Num.lit 2))

def germTurn : Gate 67 (fun x => Control.preparatory x.seen) :=
  Gate.and (atKind none .germ) (germTurnAt none)

def sameGermLine (j : Bool) : Gate 74 (fun x => Control.alignedGerm x.seen j) :=
  Gate.and (adj j).yes.widen (Gate.and (atKind (some j) .germ).widen
    (Signed.eq (headIn (some j)).addr.widen
      ((headIn none).addr.add (Signed.lit (sign j))).widen))

def beforeTurn : Gate 88 (fun x => Control.beforeWave x.seen) :=
  Gate.both (fun j => Gate.implies (sameGermLine j).widen
    (Gate.implies (aheadOf none (some j)).widen
      (Gate.and (germTurnAt (some j)).widen
        (Num.eq (localIn (some j)).marchWait.widen (Num.lit 2)))))

def afterTurn : Gate 88 (fun x => Control.afterWave x.seen) :=
  Gate.both (fun j => Gate.implies (sameGermLine j).widen
    (Gate.neg (aheadOf (some j) none).widen))

def waitForTurn : Gate 93 (fun x => Control.onHold x.seen) :=
  Gate.or (Gate.and (Num.eq (localIn none).marchWait.widen (Num.lit 3))
    (Gate.neg beforeTurn.widen))
    (Gate.and (Num.eq (localIn none).marchWait.widen (Num.lit 2))
      (Gate.neg afterTurn.widen))

def armTurn : Gate 70 (fun x => Control.armTurn x.seen) :=
  Gate.and (Gate.either (fun j => atKind none (.growth j))).widen
    (Gate.and (d := 68) (germTurnAt none).widen (Num.lt (Num.lit 1) (localIn none).marchWait).widen)

def armReady : Gate 88 (fun x => Control.armReady x.seen) :=
  (Gate.both (fun j => Gate.implies (d := 81) (atKind none (.growth j)).widen
    (Gate.implies (d := 78) (adj j).yes.widen
      (Gate.implies (d := 75) (atKind (some j) (.growth j)).widen
        (Gate.implies (d := 72) (Signed.eq (d := 64) (headIn (some j)).addr.widen
          ((headIn none).addr.add (Signed.lit (sign j))).widen).widen
            (Gate.or (d := 71) (Gate.or (d := 68) (timeCut (some j)).widen
              (Gate.and (d := 67) (germTurnAt (some j)).widen
                (Num.eq (localIn (some j)).marchWait (Num.lit 2)).widen)).widen
              (Num.lt ((headIn (some j)).age.add (Num.lit 3)) sizeU.widen).widen)).widen).widen).widen)).widen

def armFollow : Gate 88 (fun x => Control.armFollow x.seen) :=
  (Gate.both (fun j => Gate.implies (d := 81) (atKind none (.growth j)).widen
    (Gate.implies (d := 78) (adj (!j)).yes.widen
      (Gate.implies (d := 75) (atKind (some (!j)) (.growth j)).widen
        (Gate.implies (d := 72) (Signed.eq (d := 64) (headIn (some (!j))).addr.widen
          ((headIn none).addr.add (Signed.lit (sign (!j)))).widen).widen
            (Gate.neg (d := 70) (germTurnAt (some (!j))).widen).widen).widen).widen).widen)).widen

def armHold : Gate 93 (fun x => Control.armHold x.seen) :=
  Gate.or (Gate.and (Num.eq (localIn none).marchWait.widen (Num.lit 3))
    (Gate.neg armReady.widen))
    (Gate.and (Num.eq (localIn none).marchWait.widen (Num.lit 2))
      (Gate.neg armFollow.widen))

/-- Charge one old-cell waitStep on an accepted final-age
Member, even when ordinary movement is disabled at that age. -/
def crossingClock : Num 104 (fun x => (Control.marchClock x.seen).val) :=
  let rolled := tick (fun x => x.seen.center.2.marchWait)
    (Bit.pure true) (localIn none).marchWait
  (choose paidCut.widen rolled.widen
    (choose germTurn.widen
      (choose (d := 93) waitForTurn.widen (localIn none).marchWait.widen rolled.widen).widen
      (choose (d := 98) armTurn.widen
        (choose (d := 93) armHold.widen (localIn none).marchWait.widen rolled.widen).widen
        marchWait.widen))).rename (by
    intro x; simp only [Control.marchClock]; split_ifs <;> rfl)

/-- Read the kind selected by this call. Every arm starts on the
blocked phase, even on a previously corrupt latent register. -/
def enteringArm : Gate 158 (fun x => armSeed (edit x).kind) :=
  Gate.or
    (Gate.or (Rank.eq chosenHead.kind (Rank.pure (.channel false)))
      (Rank.eq chosenHead.kind (Rank.pure (.growth false))))
    (Gate.or (Rank.eq chosenHead.kind (Rank.pure (.channel true)))
      (Rank.eq chosenHead.kind (Rank.pure (.growth true))))

def firstMarch : Num 160 (fun x => (Control.startMarch (edit x).kind).val) :=
  (choose enteringArm (Num.lit Seventeen.pause) (Num.lit p₁)).rename (by
    intro x; simp only [Control.startMarch]; split_ifs <;> rfl)

def walk : Num 162 (fun x => (planned x).marchWait.val) :=
  (choose wasRetained.widen
    (choose ending.widen (Num.lit p₁) crossingClock.widen) firstMarch).rename (by
      intro x; simp only [planned,Control.assembled]; split_ifs <;> rfl)

def fartherOut (j : Bool) : Gate 157 (fun x => outward (edit x).core.val (!j)) :=
  match j with
  | false => (Signed.lt middle.widen chosenHead.addr).widen
  | true => (Signed.lt chosenHead.addr middle.widen).widen

def heir (j : Bool) : Gate 162 (fun x => Control.heir x.seen (edit x) j) :=
  Gate.and (d := 161) (Rank.eq chosenHead.kind (Rank.pure .germ)).widen
    (Gate.and (d := 160) (adj j).yes.widen
      (Gate.and (d := 159) (atKind (some j) .germ).widen
        (Gate.and (d := 158) (Bit.eq (d := 150) chosenHead.color (headIn (some j)).color.widen).widen
          (Gate.and (d := 157) (Signed.eq (d := 152) (headIn (some j)).addr.widen
            (chosenHead.addr.add (Signed.lit (sign j))).widen) (fartherOut j)))))

def endpoints (j : Bool) : Signed 166 (fun x => ((planned x).ends j).val) :=
  (Signed.ite (d := 164) wasRetained.widen (endsStep j).widen
    (Signed.ite (d := 162) (heir j) ((recIn (some j)).ends j).widen chosenHead.addr.widen)).rename (by
    intro x
    change _ = ((if Control.continuing x.seen (edit x) then Control.endsStep x.seen else Control.birthEnds x.seen (edit x)) j).val
    by_cases r : Control.continuing x.seen (edit x)
    · rw [ite_eq_left r,ite_eq_left r]
    rw [ite_eq_right r,ite_eq_right r]
    unfold Control.birthEnds
    by_cases h : Control.heir x.seen (edit x) j
    · rw [ite_eq_left h,ite_eq_left h];rfl
    rw [ite_eq_right h,ite_eq_right h])

/-- Only a retained old member can keep local pressure credit.
The permission test for this very step still used the previous credit.
A germ or a latent output holds the two color marks there. -/
def paidPressure : Num 161 (fun x => (planned x).syncWait.val) :=
  let c : Gate 155 (fun x => x.seen.center.2.kind = .member ∧ (edit x).kind = .member) :=
    Gate.and (atKind none .member).widen (Rank.eq chosenHead.kind (Rank.pure .member))
  let l : Gate 157 (fun x => x.seen.center.2.kind ≠ .vac ∧ ((edit x).kind = .germ ∨ (edit x).kind = .latent)) :=
    Gate.and (d := 156) (Gate.neg (d := 65) (atKind none .vac)).widen
      (Gate.or (d := 154) (Rank.eq chosenHead.kind (Rank.pure .germ)) (Rank.eq chosenHead.kind (Rank.pure .latent)))
  (choose (d := 159) c.widen Pressure.next.widen (choose (d := 157) l hueMarks.widen (Num.lit 0))).rename (fun x =>
    ((apply_ite (fun n : Counter 128 => n.val)
      (x.seen.center.2.kind = .member ∧ (edit x).kind = .member) (Control.syncClock x.seen)
      (if x.seen.center.2.kind ≠ .vac ∧ ((edit x).kind = .germ ∨ (edit x).kind = .latent) then Control.hueMarks x.seen else 0)).trans
      (ite_congr rfl (fun _ => rfl) fun _ => apply_ite (fun n : Counter 128 => n.val)
        (x.seen.center.2.kind ≠ .vac ∧ ((edit x).kind = .germ ∨ (edit x).kind = .latent)) (Control.hueMarks x.seen) 0)).symm)

def oldResidence : Num 86 (fun x => x.seen.center.2.nextResidence.val) :=
  (choose lateStock
    (Num.min residenceCap.widen (Num.add (recIn none).residence.widen (Num.lit 1)))
    (Num.lit 0)).rename (by
      intro x
      simp only [Control.D.nextResidence]
      split_ifs <;> rfl)

def armOn (j : Bool) (x : Sample) :=
  x.seen.center.2.kind = .member ∧ (x.seen.side j).2.kind = .member ∧ paired (Control.cells x.seen) j

def armGate (j : Bool) : Gate 86 (armOn j) :=
  (Gate.and (Gate.and (atKind none .member) (atKind (some j) .member)).widen (pairAt j)).rewrite
    (fun _ => and_assoc)

def addAt (j : Bool) (x : Sample) :=
  if armOn j x then min 38 (min (x.seen.center.2.residence.val+1)
    (max 17 (x.seen.side j).2.residence.val+1)) else 0

def strengthen (j : Bool) : Num 88 (addAt j) :=
  choose (armGate j)
    (Num.min (Num.lit 38) (Num.min (Num.add (recIn none).residence.widen (Num.lit 1))
      (Num.add (Num.max (Num.lit 17) (recIn (some j)).residence.widen) (Num.lit 1))))
    (Num.lit 0)

def paidSeat : Num 90 (fun x => (Control.addSeat x.seen).val) :=
  let g : Gate 88 (fun x => x.seen.center.2.core.val.addr.val < center x.s) :=
    Signed.lt (headIn none).addr.widen middle.widen
  (choose g (strengthen true) (strengthen false)).rename (by
    intro x
    by_cases h : x.seen.center.2.core.val.addr.val < center x.s
    · simp only [addAt,armOn,Control.addSeat,Control.facing,h,ite_true,decide_true]
      rw [apply_ite Fin.val]; congr 1
    simp only [addAt,armOn,Control.addSeat,Control.facing,h,ite_false,decide_false]
    rw [apply_ite Fin.val]; congr 1)

def keptCredit : Num 156 (fun x =>
    (if (edit x).kind = .member then Control.addSeat x.seen else x.seen.center.2.nextResidence).val) :=
  let g : Gate 154 (fun x => (edit x).kind = .member) := Rank.eq chosenHead.kind (Rank.pure .member)
  (choose g paidSeat.widen oldResidence.widen).rename (by
    intro x
    split_ifs <;> rfl)

def result (v : Sample → Control.Decision) (x : Sample) : Control.D x.s :=
  {planned x with result := v x}

variable (r : Calls) (v : Sample → Control.Decision)

def localData (b : Block 180 (fun _ => Binary.result) v) :
    Block 204 (fun _ => Binary.localData) (fun x => (result v x).toLocal) :=
  LocalView.pack (d := 172) _ {
    watch := watch r
    markWait := newWait (r := fun x => (Control.controlStep x.seen).2.2.1)
      wasRetained.widen markWait.widen
    release := newWait (r := fun x => (Control.controlStep x.seen).2.2.2)
      wasRetained.widen releaseWait.widen
    slowWait := newWait (r := fun x => Control.slowStep x.seen)
      wasRetained.widen slow.widen
    passive := chosen.passive.widen
    growWait := fun j g => (plant j g).widen
    marchWait := walk.widen
    thawWait := newWait (r := fun x => (Control.freezeStep x.seen).keep)
      (atKind none .member).widen freeze.keep.widen
    syncWait := paidPressure.widen
    raise := Bit.ite (atKind none .member).widen freeze.rise.widen
      (Bit.ite (Rank.eq chosenHead.kind (Rank.pure .germ)).widen chosenHead.color.widen (Bit.pure false))
    dir := Bit.ite wasRetained.widen direction.widen
      (Bit.ite (Rank.eq chosenHead.kind (Rank.pure .germ)).widen
        (Bit.ofGate (Signed.le middle.widen chosenHead.addr.widen)) (Bit.pure true))
    doomDepth := fun j => (Protected.next none j).widen
    growDepth := fun g j => (Protected.Lantern.writeLane g j).widen
    approval := fun j => Bit.and (Bit.and (Bit.ofGate wasRetained).widen
      (requestIn none j).on.widen) (r j).on.widen
    result := b }

def assemble (b : Block 180 (fun _ => Binary.result) v) :
    Block 212 (fun x => Binary.record x.s) (result v) :=
  RecordView.pack (d := 196) _ {
    core := (core r).widen
    ends := fun j => (endpoints j).widen
    residence := keptCredit.widen
    localPart := localData r v b }

end
end Gacs.Paper.Uniform.Template
