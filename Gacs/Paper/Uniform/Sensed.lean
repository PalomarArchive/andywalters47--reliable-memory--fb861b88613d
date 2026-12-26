module

public import Gacs.Paper.Uniform.Vacancy
public import Gacs.Paper.Uniform.LocalView
public import Gacs.Paper.Uniform.WatchView
public import Gacs.Paper.Uniform.DecisionView
public import Gacs.Paper.Uniform.TimerView
public import Gacs.Paper.Uniform.RequestView

/-! I → Upper.invisible and Upper.emit. Apply the §10 mask inside
the fixed expression. Hidden sides become the computed canonical
vacancy. A vacant center or a hidden side clears adjacency. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

abbrev Spot := Option Bool

def atSite (j : Spot) (x : Sample) : D x.s :=
  match j with
  | none => x.seen.center.2
  | some k => (x.seen.side k).2

def beforeMask (j : Spot) (x : Sample) : D x.s :=
  match j with
  | none => x.old.center.2
  | some k => (x.old.side k).2

def oldRecord (j : Spot) : Block 1 (fun x => Binary.record x.s) (beforeMask j) :=
  match j with
  | none => control .center
  | some false => control .left
  | some true => control .right

def oldKind (j : Spot) : Rank 22 (fun x => (beforeMask j x).kind) :=
  let a := RecordView.unpack (d := 0) _ ((oldRecord j).widen (k := 8))
  let b := CellView.unpack (d := 3) _ a.core
  (HeadView.unpack (d := 10) _ b.head).kind

def oldLive (j : Bool) : Gate 25 (fun x => (x.old.side j).2.kind.live) :=
  Rank.live (d := 21) (oldKind (some j))

def hasCenter : Gate 27 (fun x => x.old.center.2.kind ≠ .vac) :=
  Gate.neg (d := 25) (Rank.eq (oldKind none) (Rank.pure .vac))

def maskedRecord (j : Spot) : Block 48 (fun x => Binary.record x.s) (atSite j) :=
  match j with
  | none => (oldRecord none).widen
  | some k =>
    let w := Block.ite (d := 46) (p := fun x => (x.old.side k).2.kind.live)
      (A := fun x => Binary.record x.s)
      (a := beforeMask (some k)) (b := fun x => Control.blankData x.s)
      ((oldLive k).widen) ((oldRecord (some k)).widen) emptyRecord
    w.rename (by
      intro x; simp only [atSite,Sample.seen,Control.masked,beforeMask,Control.vac]
      split_ifs <;> rfl)

def adj (j : Bool) : Bit 30 (fun x => x.seen.adjacent j) :=
  Bit.ite (p := fun x => x.old.center.2.kind ≠ .vac ∧ (x.old.side j).2.kind.live)
    (d := 28) (Gate.and hasCenter ((oldLive j).widen)) ((adjacency j).widen) (Bit.pure false)

def recIn (j : Spot) : RecordView 51 (atSite j) :=
  RecordView.unpack (d := 40) _ (maskedRecord j)

def cellIn (j : Spot) : CellView 58 (fun x => (atSite j x).core.val) :=
  CellView.unpack (d := 43) _ (recIn j).core

def headIn (j : Spot) : HeadView 62 (fun x => (atSite j x).core.val.toHead) :=
  HeadView.unpack (d := 50) _ (cellIn j).head

def localIn (j : Spot) : LocalView 61 (fun x => (atSite j x).toLocal) :=
  LocalView.unpack (d := 43) _ (recIn j).localPart

def watchIn (j : Spot) : WatchView 68 (fun x => (atSite j x).toWatch) :=
  WatchView.unpack (d := 53) _ (localIn j).watch

def timerIn (j : Spot) : TimerView 69 (fun x => (atSite j x).death) :=
  TimerView.unpack (d := 60) _ (watchIn j).death

def requestIn (j : Spot) (k : Bool) : RequestView 69 (fun x => (atSite j x).req k) :=
  RequestView.unpack (d := 60) _ ((watchIn j).req k)

def decisionIn : DecisionView 64 (fun x => x.seen.center.2.result) :=
  DecisionView.unpack (d := 53) _ (localIn none).result

end
end Gacs.Paper.Uniform.Template
