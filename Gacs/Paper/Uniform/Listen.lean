module

public import Gacs.Paper.Uniform.Offset

/-! I → Upper.emit. The correction gate for a frozen member
checks both neighboring inputs. The separate March proposal is
accepted only after its old and proposed sibling tests. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical
noncomputable section

def memberAt (i : Spot) : Gate 68 (fun x => regularMember (site i x)) :=
  Gate.and (atKind i .member).widen (inside i)

def matched (j : Bool) : Gate 71 (fun x => Matched (site none x) (site (some j) x) j) :=
  let a := (headIn (some j)).addr.widen (k := 63) |>.eq
    ((headIn none).addr.add (Signed.lit (sign j)))
  let b := Bit.eq (headIn none).color (headIn (some j)).color
  (Gate.and ((memberAt none).widen (k := 70))
    (Gate.and (memberAt (some j)).widen (Gate.and a b.widen))).rewrite
    (by intro x; exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.this,h.that,h.next,h.fit⟩⟩)

def directed (i : Spot) (j : Bool) : Gate 62 (fun x => points (site i x).frozen j) :=
  match j with
  | false => (cellIn i).frozen.lt (Signed.lit 0)
  | true => (Signed.lit 0).lt (cellIn i).frozen

def held (i : Spot) : Gate 64 (fun x => (site i x).frozen.val ≠ 0) :=
  Gate.neg ((cellIn i).frozen.eq (Signed.lit 0))

def agrees (j : Bool) : Gate 66 (fun x =>
    agreesAt (Control.pulseRead x.seen).center ((Control.pulseRead x.seen).side j)) :=
  Gate.and (held (some j)).widen (Bit.eq (localIn (some j)).raise (localIn none).raise)

def canListen (j : Bool) : Gate 93 (fun x =>
    listens (Control.pulseRead x.seen) x.seen.center.2.depth j) :=
  Gate.and (directed none j).widen
    (Gate.and (directed (some (!j)) j).widen
      (Gate.and (Num.lt (Num.lit 1) ((watchIn none).depth (!j)).widen)
        (Gate.and (Gate.both (fun r => Gate.and (adj r).yes.widen (matched r).widen))
          (Gate.and (agrees (!j)).widen
            (Gate.and (Signed.eq (signedJump (!j)).widen (Signed.lit 1))
              (Gate.and (Signed.lt (Signed.lit 0) (signedJump j).widen)
                (Gate.or (Signed.lt (Signed.lit 1) (signedJump j).widen) (agrees j).widen)))))))

def correct : Gate 95 (fun x => Seventeen.moves (Control.pulseRead x.seen) x.seen.center.2.depth) :=
  Gate.either canListen

def marchFire : Bit 66 (fun x => (waitStep true x.seen.center.2.marchWait).1) :=
  fires (fun x => x.seen.center.2.marchWait) (Bit.pure true) (localIn none).marchWait

def marchAge : Num 96 (fun x => (Control.movement x.seen).1.age.val) :=
  (choose (Gate.and marchFire.yes.widen marchOk)
    (ageAt nextCenter).widen (headIn none).age.widen).rename
    (by intro x; simp only [Control.movement,Control.marchStep]; split_ifs <;> rfl)

def marchWait : Num 98 (fun x => (Control.movement x.seen).2.val) :=
  let m := (localIn none).marchWait
  let rolled := tick (fun x => x.seen.center.2.marchWait) (Bit.pure true) m
  let c : Gate 96 (fun x => 0 < x.seen.center.2.marchWait.val ∧
      x.seen.center.2.marchWait.val ≤ pause ∧ ¬mayMarch (Control.cells x.seen)) :=
    Gate.and (Num.lt (Num.lit 0) (m.widen (k := 92)))
    (Gate.and (Num.le m.widen (Num.lit pause)) (Gate.neg marchOk))
  (choose c (Num.lit halfway.val) rolled.widen).rename
    (by intro x; simp only [Control.movement,Control.marchStep]; split_ifs <;> rfl)

end
end Gacs.Paper.Uniform.Template
