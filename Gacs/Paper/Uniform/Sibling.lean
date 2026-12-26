module

public import Gacs.Paper.Uniform.ClockTest

/-! I → Upper.emit. The same comparison expressions apply
before and after the proposed one-step March advance. The
proposal is an old-state computation, not a second update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen
open scoped Classical
noncomputable section

structure Date where
  pos : Spot
  increment : Bool

def now (i : Spot) : Date := ⟨i,false⟩
def nextCenter : Date := ⟨none,true⟩

def dated (i : Date) (x : Sample) : Cell x.s :=
  let z := site i.pos x
  {z with age := if i.increment then (Thirteen.plus z).age else z.age}

def ageAt (i : Date) : Num 68 (fun x => (dated i x).age.val) := by
  have rise := (headIn i.pos).age.add (Num.lit 1)
  have choice : Num 68 (fun x => if (site i.pos x).age.val + 1 < x.s.U then
      (site i.pos x).age.val+1 else (site i.pos x).age.val) :=
    choose (d := 66) (rise.lt sizeU.widen) rise.widen (headIn i.pos).age.widen
  cases k : i.increment
  · exact (headIn i.pos).age.widen.rename (by intro x; simp [dated,k,site])
  exact choice.rename (by intro x; simp only [dated,k,ite_true,Thirteen.plus]; split <;> rfl)

def stageAt (i : Date) : Gate 72 (fun x => gGrowing (dated i x)) :=
  Gate.and
    (Num.le (Num.add (cellIn i.pos).stageStart.widen
      (Num.div (Num.mul ratio.widen (cellIn i.pos).size.widen) (Num.lit 10))) (ageAt i))
    (Num.lt (ageAt i) (cellIn i.pos).stageEnd.widen)

def orderAt (i j : Date) : Gate 73 (fun x => layer (dated i x) (dated j x)) :=
  Gate.and (Num.le (ageAt j).widen (ageAt i).widen)
    (Num.le (ageAt i).widen ((ageAt j).add (Num.lit 1)))

def turnover (i j : Date) : Gate 73 (fun x => cutPair (dated i x) (dated j x)) :=
  Gate.and (Num.eq (ageAt i) (Num.lit 0)) (Num.eq (ageAt j) (sizeU.sub (Num.lit 1)).widen)

def togetherAt (i j : Date) : Gate 76 (fun x => common (dated i x) (dated j x)) :=
  Gate.or (Gate.and (aheadOf i.pos j.pos).widen (orderAt i j))
    (Gate.and (aheadOf j.pos i.pos).widen (orderAt j i))

def splitAt (i j : Date) : Gate 76 (fun x => straddle (dated i x) (dated j x)) :=
  Gate.or (Gate.and (aheadOf i.pos j.pos).widen (turnover i j))
    (Gate.and (aheadOf j.pos i.pos).widen (turnover j i))

def alongAt (i : Spot) : Gate 70 (fun x => along (site i x).kind) :=
  Gate.or (Gate.or (atKind i (.channel false)) (atKind i (.growth false)))
    (Gate.or (atKind i (.channel true)) (atKind i (.growth true)))

def supportsGrowth (i j : Spot) (k : Bool) :
    Gate 74 (fun x => growthLink (site i x) (site j x) k) :=
  let tone := Bit.eq (cellIn i).dominant (cellIn j).dominant
  (Gate.and
    (Gate.implies (Gate.and (atKind i .member).widen (atKind j (.growth k)).widen)
      (Gate.and ((cellIn i).growing k).yes.widen tone.widen))
    (Gate.implies (Gate.and (alongAt i) (alongAt j))
      (Gate.and (Rank.eq (headIn i).kind.widen (headIn j).kind.widen) tone.widen))).rewrite
    (by intro x; exact and_congr and_imp and_imp)

def sameCell (i j : Date) (k : Bool) :
    Gate 77 (fun x => sameWork (dated i x) (dated j x) k) :=
  Gate.and (togetherAt i j)
    ((Gate.and
      (Gate.and
        (Signed.eq (headIn j.pos).addr.widen
          ((headIn i.pos).addr.add (Signed.lit (sign k))).widen)
        (Gate.iff (atKind i.pos .germ).widen (atKind j.pos .germ).widen))
      (Gate.and (supportsGrowth i.pos j.pos k)
        (supportsGrowth j.pos i.pos (!k)))).rewrite (fun _ => and_assoc))

/-- A completed Member cannot emerge as a post-Finish
Germ. Test this both now and at the proposed increment. -/
def validCrossing (i j : Date) :
    Gate 75 (fun x => validCut (dated i x) (dated j x)) :=
  Gate.neg (Gate.and
    (Gate.and (atKind i.pos .germ).widen (atKind j.pos .member).widen)
    (turnover i j) |>.rewrite (fun _ => and_assoc))

def splitCell (i j : Date) (k : Bool) :
    Gate 78 (fun x => splitWork (dated i x) (dated j x) k) :=
  (Gate.and (d := 77)
    (Signed.eq (offset j.pos).widen ((offset i.pos).add (Signed.lit (sign k))).widen)
    (Gate.and (splitAt i j)
      (Gate.and (validCrossing i j) (validCrossing j i)))).rewrite (by
    intro x
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩)

def agreementAt (i j : Date) : Gate 80 (fun x => gAgree (dated i x) (dated j x)) :=
  Gate.implies (atKind i.pos .germ).widen
    (Gate.implies (atKind j.pos .germ).widen
      (Gate.implies (stageAt i).widen
        (Gate.implies (stageAt j)
          (Gate.and
            ((Num.eq (cellIn i.pos).size.widen (cellIn j.pos).size.widen).rewrite
              (q := fun x => (site i.pos x).size = (site j.pos x).size)
              (fun _ => Fin.val_inj))
            (Bit.eq (cellIn i.pos).dominant.widen (cellIn j.pos).dominant.widen)))))

def sib (i j : Date) (k : Bool) :
    Gate 84 (fun x => siblings (dated i x) (dated j x) k) :=
  Gate.and (livingAt i.pos).widen
    (Gate.and (livingAt j.pos).widen
      (Gate.and (Gate.or (sameCell i j k).widen (splitCell i j k).widen)
        (Gate.and (Bit.eq (headIn i.pos).color.widen (headIn j.pos).color.widen)
          (agreementAt i j))))

def pairAt (j : Bool) : Gate 85 (fun x => paired (Control.cells x.seen) j) :=
  Gate.and (adj j).yes.widen (sib (now none) (now (some j)) j)

end
end Gacs.Paper.Uniform.Template

