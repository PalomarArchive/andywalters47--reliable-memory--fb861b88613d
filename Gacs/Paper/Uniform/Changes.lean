module

public import Gacs.Paper.Uniform.Stage
public import Gacs.Paper.Uniform.FieldDepth

/-! I → Upper.emit. The alternatives for a live old head.
Decision consumes the *old* latch in preference to local
maintenance. Finish preserves the physical Color. The simultaneous decision writer is separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical Control
noncomputable section

def decision : Gate 69 (fun x => Control.decision x.seen) :=
  Gate.and (Num.eq (headIn none).age.widen process.widen)
    (Gate.and (Gate.neg (timeCut none)) (atKind none .member).widen)

namespace Protected.Lantern
open Control.Lantern
def point (m n : Bool) : Num 3 (fun x => centerAt x.s m n) :=
  match m,n with
  | false,false => (sizeQ.div (Num.lit 2)).sub (Num.lit 3600000000)
  | false,true => (sizeQ.div (Num.lit 2)).sub (Num.lit 1200000000)
  | true,false => (sizeQ.div (Num.lit 2)).add (Num.lit 1200000000)
  | true,true => (sizeQ.div (Num.lit 2)).add (Num.lit 3600000000)

def packed : Num 69 (fun x => numeral x.seen.center.2.result) :=
  let perm (b : Bool) := Bit.and (Bit.not decisionIn.doomed) (decisionIn.growing b).widen
  (((Num.lit 1).add (perm false)).add ((Num.lit 2).mul (perm true))).add
    ((Num.lit 4).mul decisionIn.color.widen)

def writeLane (m n : Bool) : Num 172 (fun x => (lane x.seen m n).val) :=
  let target : Signed 62 _ := (Signed.ofNat (point m n)).widen
  let left : Gate 88 (fun x => fromLeft x.seen m n) := Gate.and (port false)
    (Signed.lt target (headIn none).addr).widen
  let right : Gate 88 (fun x => fromRight x.seen m n) := Gate.and (port true)
    (Signed.lt (headIn none).addr target).widen
  let own := (localIn none).growDepth m n
  (choose (atKind none .member).widen
    (choose decision.widen (count packed).widen
      (choose grow.widen
        (choose left.widen ((localIn (some false)).growDepth m n).widen
          (choose right ((localIn (some true)).growDepth m n).widen own.widen)) own.widen))
    (Num.lit (Thirteen.count 1).val)).widen.rename (by
      intro x
      unfold lane
      dsimp only
      split_ifs <;> first | rfl | contradiction)

end Protected.Lantern

def terminal : Gate 71 (fun x => Control.terminal x.seen) :=
  Gate.or (headIn none).doomed.yes.widen
    (Gate.and (atKind none .germ).widen (Gate.neg (inside none)))

def updatedHead : Block 127 (fun x => Binary.head x.s)
    (fun x => (Control.liveCore x.seen).val.toHead) :=
  HeadView.pack (d := 107) _ {
    kind := (headIn none).kind.widen
    addr := (headIn none).addr.widen
    age := newAge
    color := (headIn none).color.widen
    doomed := (Bit.ite decision.widen decisionIn.doomed.widen Protected.headDoom).widen }

def growthBits (j : Bool) : Bit 100 (fun x => (Control.liveCore x.seen).val.growing j) :=
  (Bit.ite decision.widen
    (Bit.and (Bit.not decisionIn.doomed).widen (decisionIn.growing j).widen)
    (Bit.ite (p := fun x => x.seen.center.2.kind = .member) (atKind none .member).widen
      (Bit.and (Bit.not Protected.doom) (Protected.growth j).widen).widen
      ((cellIn none).growing j).widen)).rename (by
      intro x; simp only [Control.liveCore]; split_ifs <;> rfl)

/-- The bit on side j, if the next cell of the home stands there, and the own bit otherwise. -/
def bitFrom (j : Bool) : Bit 74 (fun x =>
    if (x.seen.adjacent j ∧ (x.seen.side j).2.kind = .germ ∧
        (x.seen.side j).2.sprout.addr.val = x.seen.center.2.sprout.addr.val + sign j) ∧
      layer (x.seen.side j).2.sprout.toCell x.seen.center.2.sprout.toCell then (x.seen.side j).2.sprout.dominant
    else x.seen.center.2.sprout.dominant) :=
  Bit.ite (Gate.and (onLine j).widen (layerAt (some j) none).widen)
    (cellIn (some j)).dominant.widen (cellIn none).dominant.widen

def dominant : Bit 100 (fun x => Control.dominantStep x.seen) :=
  Bit.ite (Gate.neg (atKind none .germ).widen)
    (Bit.ite decision.widen decisionIn.color.widen
      (Bit.ite (atKind none .member).widen Protected.tone.widen (cellIn none).dominant.widen))
    (Bit.ite (d := 76) (central none).widen
      (Bit.ite (d := 74) randomDate.widen entropy.widen (cellIn none).dominant.widen)
      (fromCenter (d := 8) (fun j => (bitFrom j).widen))).widen

def updatedCell : Block 129 (fun x => Binary.cell x.s)
    (fun x => (Control.liveCore x.seen).val) :=
  -- The signed pressure guard finishes later than the body.
  -- Pack the independent body first, then append it to the new head.
  let c := cellIn none
  let v (x : Sample) := {(Control.liveCore x.seen).val with toHead := (site none x).toHead}
  let body := CellView.pack (d := 99) v {
    head := c.head.widen
    growing := fun j => (growthBits j).widen
    creating := fun j => (c.creating j).widen
    size := size
    dominant := dominant.widen
    stageStart := start.widen
    stageEnd := finish.widen
    frozen := c.frozen.widen }
  let q := fun x : Sample => Binary.pair (Binary.both Binary.bit)
    (Binary.pair (Binary.both Binary.bit) (Binary.pair (Binary.number (5*x.s.Q+1))
      (Binary.pair Binary.bit (Binary.pair (Binary.number x.s.U)
        (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) Binary.pin)))))
  let z (x : Sample) := ((v x).growing,(v x).creating,(v x).size,(v x).dominant,
    (v x).stageStart,(v x).stageEnd,(v x).frozen)
  let suffix := Block.right (fun x => Binary.head x.s) q (fun x => ((v x).toHead,z x))
    (shiftHead.widen (k := 125)) body
  combine (fun x => Binary.head x.s) q (fun x => ((Control.liveCore x.seen).val.toHead,z x))
    shiftHead.widen updatedHead suffix.widen

def finishHead : Block 80 (fun x => Binary.head x.s)
    (fun x => (Control.finishCore x.seen).val.toHead) :=
  HeadView.pack (d := 60) _ {
    kind := Rank.pure .member
    addr := (offset none).widen
    age := Num.lit 0
    color := (headIn none).color.widen
    doomed := (headIn none).doomed.widen }

def finishCell : Block 98 (fun x => Binary.cell x.s)
    (fun x => (Control.finishCore x.seen).val) :=
  let c := cellIn none
  CellView.pack (d := 72) _ {
    head := finishHead
    growing := fun _ => Bit.pure false
    creating := fun j => (c.creating j).widen
    size := c.size.widen
    dominant := c.dominant.widen
    stageStart := c.stageStart.widen
    stageEnd := c.stageEnd.widen
    frozen := c.frozen.widen }

def retiredHead : Block 74 (fun x => Binary.head x.s)
    (fun x => (Control.killed x.seen).val.toHead) :=
  let h := headIn none
  HeadView.pack (d := 54) _ {
    kind := Rank.pure .latent
    addr := h.addr
    age := h.age
    color := h.color
    doomed := h.doomed }

def retiredCell : Block 92 (fun x => Binary.cell x.s)
    (fun x => (Control.killed x.seen).val) :=
  let c := cellIn none
  CellView.pack (d := 66) _ {
    head := retiredHead
    growing := fun j => (c.growing j).widen
    creating := fun j => (c.creating j).widen
    size := c.size.widen
    dominant := c.dominant.widen
    stageStart := c.stageStart.widen
    stageEnd := c.stageEnd.widen
    frozen := c.frozen.widen }

end
end Gacs.Paper.Uniform.Template

