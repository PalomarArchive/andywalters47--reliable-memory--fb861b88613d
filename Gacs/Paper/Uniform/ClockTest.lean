module

public import Gacs.Paper.Uniform.Sensed

/-! I → Upper.emit. Local addresses, progress within a germ
stage, and the age comparisons in Definition 13.4. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical
noncomputable section

abbrev site (i : Spot) (x : Sample) := (atSite i x).core.val

def Gate.iff {d : ℕ} {p q : Sample → Prop} (a : Gate d p) (b : Gate d q) :
    Gate (d+4) (fun x => p x ↔ q x) :=
  (Num.eq a b).rewrite (by intro x; by_cases h : p x <;> by_cases k : q x <;> simp [h,k])

def atKind (i : Spot) (k : Kind) : Gate 66 (fun x => (site i x).kind = k) :=
  Rank.eq (headIn i).kind (Rank.pure k)

def livingAt (i : Spot) : Gate 65 (fun x => (site i x).kind.live) :=
  Rank.live (d := 61) (headIn i).kind

def timeCut (i : Spot) : Gate 66 (fun x => cut x.s (site i x).age.val) :=
  Num.eq (headIn i).age (Num.sub sizeU.widen (Num.lit 1))

def inside (i : Spot) : Gate 67 (fun x => innerAddr x.s (site i x).addr.val) :=
  Gate.and (Signed.le (Signed.lit 0) (headIn i).addr)
    (Signed.lt (headIn i).addr (Signed.ofNat sizeQ.widen))

def offset (i : Spot) : Signed 66 (fun x => Twelve.index (site i x).toHead) :=
  (headIn i).addr.mod sizeQ.widen (fun x => by have h := (stages x.s).1; omega)

def endPos (j : Bool) : Signed 2 (fun x => endAddr x.s j) :=
  match j with
  | false => Signed.lit 0
  | true => (Signed.ofNat sizeQ).sub (Signed.lit 1)

def atEndCell (i : Spot) (j : Bool) : Gate 71 (fun x => endCell j (site i x).toHead) :=
  (offset i).eq (endPos j).widen

def germEdge (j : Bool) : Signed 4 (fun x => germEnd x.s j) :=
  match j with
  | false => ((Signed.lit (-2)).mul (Signed.ofNat sizeQ)).widen
  | true => ((Signed.lit 3).mul (Signed.ofNat sizeQ)).sub (Signed.lit 1)

def expandingAt (i : Spot) : Gate 68 (fun x => gGrowing (site i x)) :=
  Gate.and
    (Num.le (Num.add (cellIn i).stageStart.widen
      (Num.div (Num.mul ratio.widen (cellIn i).size.widen) (Num.lit 10)))
      (headIn i).age.widen)
    (Num.lt (headIn i).age.widen (cellIn i).stageEnd.widen)

def distance (i : Spot) : Signed 65 (fun x => centerDist (site i x)) :=
  ((headIn i).addr.sub middle.widen).abs

def aheadOf (i j : Spot) : Gate 69 (fun x => ahead (site i x) (site j x)) :=
  (distance i).lt (distance j)

def layerAt (i j : Spot) : Gate 67 (fun x => layer (site i x) (site j x)) :=
  Gate.and (Num.le (headIn j).age.widen (headIn i).age.widen)
    (Num.le (headIn i).age.widen ((headIn j).age.add (Num.lit 1)))

def cutAcross (i j : Spot) : Gate 67 (fun x => cutPair (site i x) (site j x)) :=
  Gate.and (Num.eq (headIn i).age (Num.lit 0)) (timeCut j)

def commonAt (i j : Spot) : Gate 72 (fun x => common (site i x) (site j x)) :=
  Gate.or (Gate.and (aheadOf i j) (layerAt i j).widen)
    (Gate.and (aheadOf j i) (layerAt j i).widen)

def straddleAt (i j : Spot) : Gate 72 (fun x => straddle (site i x) (site j x)) :=
  Gate.or (Gate.and (aheadOf i j) (cutAcross i j).widen)
    (Gate.and (aheadOf j i) (cutAcross j i).widen)

end
end Gacs.Paper.Uniform.Template
