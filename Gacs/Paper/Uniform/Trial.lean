module

public import Gacs.Paper.Uniform.Start

/-! I → Upper.emit. A tentative receiving address and the raw
fields of the possible child are computed on all triples. The
membership, inner/outer and compatibility guards decide whether
the candidate may be used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical Control
noncomputable section

def slot (j : Bool) : Signed 63 (fun x => Control.slot x.seen j) :=
  (headIn (some j)).addr.sub (Signed.lit (sign j))

def inRange (j : Bool) (x : Sample) :=
  Control.slot x.seen j ∈ Set.Ico (-(2*(x.s.Q:ℤ))) (3*(x.s.Q:ℤ))

def slotIn (j : Bool) : Gate 68 (inRange j) :=
  Gate.and
    (Signed.le ((Signed.lit 2).mul (Signed.ofNat sizeQ)).flip.widen (slot j))
    (Signed.lt (slot j) ((Signed.lit 3).mul (Signed.ofNat sizeQ)).widen)

def trialAddress (j : Bool) (x : Sample) : Address x.s :=
  if h : inRange j x then ⟨Control.slot x.seen j,h⟩ else centerAddress x.s

def candidate (j : Bool) : Signed 70 (fun x => (trialAddress j x).val) :=
  (Signed.ite (slotIn j) (slot j).widen middle.widen).rename
    (by intro x; rw [trialAddress]; split_ifs <;> rfl)

def trial (j : Bool) (k : Kind) (x : Sample) :=
  animate (site none x) (site (some j) x) k (trialAddress j x)

def passes (j : Bool) : Gate 66 (fun x => marksPass x.s (site (some j) x).age.val) :=
  let t := (headIn (some j)).age
  Gate.and (Num.le process.widen t.widen) (Num.le t.widen growing.widen)

/-- The head of a trial. Only a newborn member corrects the mark. -/
def proposedHead (j : Bool) (k : Kind) (other : k ≠ .member) :
    Block 82 (fun x => Binary.head x.s) (fun x => (trial j k x).toHead) :=
  let h := headIn (some j)
  HeadView.pack (d := 62) _ {
    kind := Rank.pure k
    addr := candidate j
    age := h.age.widen
    color := h.color.widen
    doomed := h.doomed.widen.rename (fun x => congrArg Bool.toNat
      (animate_other (site none x) (site (some j) x) (i := trialAddress j x) other).symm) }

def proposed (j : Bool) (k : Kind) (other : k ≠ .member) :
    Block 100 (fun x => Binary.cell x.s) (trial j k) :=
  let a := cellIn none
  let b := cellIn (some j)
  CellView.pack (d := 74) _ {
    head := proposedHead j k other
    growing := fun z => (b.growing z).widen
    creating := fun z => (a.creating z).widen
    size := b.size.widen
    dominant := b.dominant.widen
    stageStart := by
      cases k with
      | germ => exact b.stageStart.widen
      | _ => exact a.stageStart.widen
    stageEnd := by
      cases k with
      | germ => exact b.stageEnd.widen
      | _ => exact a.stageEnd.widen
    frozen := by
      cases k with
      | channel j | growth j => cases j <;> exact Signed.lit 0
      | _ => exact a.frozen.widen }

def memberHead (j : Bool) :
    Block 88 (fun x => Binary.head x.s) (fun x => (trial j .member x).toHead) :=
  let h := headIn (some j)
  HeadView.pack (d := 68) _ {
    kind := Rank.pure .member
    addr := (candidate j).widen
    age := h.age.widen
    color := h.color.widen
    doomed := (Bit.and h.doomed.widen (Bit.ofGate (passes j))).widen }

def proposedMember (j : Bool) :
    Block 106 (fun x => Binary.cell x.s) (trial j .member) :=
  let a := cellIn none
  let b := cellIn (some j)
  CellView.pack (d := 80) _ {
    head := memberHead j
    growing := fun z => (b.growing z).widen
    creating := fun z => (a.creating z).widen
    size := b.size.widen
    dominant := b.dominant.widen
    stageStart := a.stageStart.widen
    stageEnd := a.stageEnd.widen
    frozen := a.frozen.widen }

def usualAt (j : Bool) : Gate 75 (fun x => usual x.s (trialAddress j x).val) :=
  Gate.and
    (Signed.le (Signed.ofNat sizeQ).flip.widen (candidate j))
    (Signed.lt (candidate j) ((Signed.lit 2).mul (Signed.ofNat sizeQ)).widen)

def onArm (j l : Bool) : Gate 74 (fun x => arm x.s l (trialAddress j x).val) :=
  match l with
  | false => Signed.lt (candidate j) (Signed.lit 0)
  | true => Signed.le (Signed.ofNat sizeQ).widen (candidate j)

def lawful (j : Bool) (k : Kind) : Gate 77 (fun x => Twelve.legal (trial j k x).toHead) :=
  match k with
  | .vac | .latent | .germ => Gate.pure True
  | .member => Gate.and (Signed.le (Signed.lit 0) (candidate j).widen)
      (Signed.lt (candidate j).widen (Signed.ofNat sizeQ.widen))
  | .growth l => Gate.and (usualAt j).widen (onArm j l).widen
  | .channel l => Gate.and (usualAt j).widen (Gate.and (onArm j l).widen
      (Gate.and
        (Signed.le ((Signed.ofNat sizeQ).flip.add (Signed.lit 1)).widen (candidate j))
        (Signed.le (candidate j) (((Signed.lit 2).mul (Signed.ofNat sizeQ)).sub (Signed.lit 2)).widen)))

def compatible (j : Bool) (k : Kind) :
    Gate 76 (fun x => Fourteen.compatible (site (some j) x) j k) :=
  let t := some j
  (Gate.and (Gate.and (Gate.pure k.live)
    (Gate.and (livingAt t).widen
      (Gate.and (Gate.iff (Gate.pure (k = .germ)) (atKind t .germ).widen)
        (Gate.and
          (Gate.implies (Gate.pure (k = .member))
            (Gate.implies (atKind t (.growth j)).widen ((cellIn t).growing j).yes.widen))
          (Gate.implies (atKind t .member).widen
            (Gate.implies (Gate.pure (k = .growth (!j))) ((cellIn t).growing (!j)).yes.widen))))))
    (Gate.implies (Gate.pure (along k))
      (Gate.implies (alongAt t).widen
        (Rank.eq (Rank.pure k) (headIn t).kind.widen)))).rewrite (by
          intro x; simp only [Fourteen.compatible,and_assoc]; rfl)

def accepts (j : Bool) (k : Kind) : Gate 80 (fun x => x.seen.adjacent j ∧ inRange j x ∧
    Twelve.legal (trial j k x).toHead ∧ Fourteen.compatible (site (some j) x) j k) :=
  Gate.and (adj j).yes.widen
    (Gate.and (slotIn j).widen (Gate.and (lawful j k) (compatible j k).widen))

end
end Gacs.Paper.Uniform.Template
