module

public import Gacs.Paper.Uniform.PulseControl

/-! §§13.1–2 and 20.4. The same old member ports determine both
the agreement counters and the two potential donors. Each depth
is indexed first by the field being protected, then by the side
of support. The process decision has priority in Changes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Protected
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def pick {s : Level} : Option Bool → Control.D s → Track Bool
  | none => Control.doomTrack
  | some j => Control.growTrack j

def bit (r i : Option Bool) : Bit 62 (fun x => (pick r (atSite i x)).field) :=
  match r with
  | none => (headIn i).doomed
  | some j => ((cellIn i).growing j).widen

def seen (r i : Option Bool) (j : Bool) : Num 61 (fun x => ((pick r (atSite i x)).seen j).val) :=
  match r with
  | none => (localIn i).doomDepth j
  | some g => (localIn i).growDepth g j

def port (j : Bool) : Gate 87 (fun x => Control.fieldPort x.seen j) :=
  Gate.and (Gate.and (pairAt j) (Gate.neg (atEndCell none j).widen))
    (Gate.and (atKind none .member).widen (atKind (some j) .member).widen)

def next (r : Option Bool) (j : Bool) : Num 90 (fun x =>
    (Control.fieldCount x.seen (pick r) j).val) :=
  let go := Gate.and (port j) (Bit.eq (bit r none).widen (bit r (some j)).widen)
  (choose go (count ((seen r (some j) j).add (Num.lit 1))).widen
    (Num.lit (Thirteen.count 1).val)).rename (by
      intro x; unfold Control.fieldCount
      dsimp only
      exact (apply_ite (fun n : Depth => n.val) _ _ _).symm)

def grants (r : Option Bool) (j : Bool) : Gate 88 (fun x =>
    Control.grantsBit x.seen (pick r) j) :=
  Gate.and (port j)
    (Gate.and (Num.eq (seen r (some j) j).widen (Num.lit healSpan))
      (Num.lt (seen r none (!j)).widen (Num.lit healSpan)))

def value (r : Option Bool) : Bit 92 (fun x => Control.fieldBit x.seen (pick r)) :=
  Bit.ite (grants r false).widen (bit r (some false)).widen
    (Bit.ite (grants r true) (bit r (some true)).widen (bit r none).widen)

def stable : Gate 68 (fun x => Control.steady x.s (site none x).age.val) :=
  let t := (headIn none).age
  Gate.or ((t.add (Num.lit delta)).le process.widen)
    (Num.le (process.add (Num.lit delta)).widen t.widen)

def retire : Gate 69 (fun x => Control.doomPhase x.s (site none x).age.val) :=
  let t := (headIn none).age
  Gate.and stable
    (Gate.and (Num.le sizeU.widen t.widen)
      (Num.le (Num.add t.widen ((Num.lit 7).mul sizeQ).widen) sizeU.widen))

def grow : Gate 69 (fun x => Control.growPhase x.s (site none x).age.val) :=
  let t := (headIn none).age
  Gate.and stable
    (Gate.and (Num.le (Num.lit delta) t.widen)
      (Num.lt (t.add (Num.lit 1)).widen sizeU.widen))

def doom : Bit 94 (fun x => Control.keepDoom x.seen) :=
  Bit.ite retire.widen (value none) (headIn none).doomed.widen

/-- Member age zero clears the old head bit only. Keep the original
mask for growth, including on a corrupted input. -/
def relief : Gate 81 (fun x => Control.relief x.seen) :=
  Gate.and (timeCut none).widen (Gate.either (fun j =>
    Gate.and (adj j).yes.widen (Gate.and (matched j).widen
      (Num.eq (headIn (some j)).age.widen (Num.lit 0)))))

def sided : Gate 92 (fun x => x.s.U < (site none x).age.val+7*x.s.Q ∧
    ∃ j, Control.grantsBit x.seen Control.doomTrack j ∧ ((Control.cells x.seen).side j).doomed = false) :=
  let t := (headIn none).age
  Gate.and (d := 91) (Num.lt (d := 88) sizeU.widen (Num.add (d := 87) t.widen ((Num.lit (d := 0) 7).mul sizeQ).widen))
    (Gate.either (d := 89) (r := fun x j => Control.grantsBit x.seen Control.doomTrack j ∧
        ((Control.cells x.seen).side j).doomed = false)
      (fun j => Gate.and (grants none j) (headIn (some j)).doomed.no.widen))

def fewMarks (j : Bool) : Gate 80 (fun x => (x.seen.center.2.doomDepth j).val ≠ healSpan) :=
  Gate.neg (Num.eq (seen none none j) (Num.lit healSpan)).widen

def lastAges : Gate 80 (fun x => x.s.U ≤ (site none x).age.val+2) :=
  let t := (headIn none).age
  let late : Gate 69 (fun x => x.s.U ≤ (site none x).age.val+2) :=
    Num.le sizeU.widen (t.add (Num.lit 2)).widen
  late.widen

def atCenter : Gate 80 (fun x => (site none x).addr.val = center x.s) :=
  let here : Gate 67 (fun x => (site none x).addr.val = center x.s) := (headIn none).addr.eq middle.widen
  here.widen

def lonely : Gate 88 (fun x => x.seen.center.2.kind = .member ∧ x.s.U ≤ (site none x).age.val+2 ∧
    (site none x).addr.val = center x.s ∧ ∀ j, (x.seen.center.2.doomDepth j).val ≠ healSpan) :=
  Gate.and (d := 87) (atKind none .member).widen
    (Gate.and (d := 86) lastAges.widen (Gate.and (d := 85) atCenter.widen
      (Num.widen (d := 81) (Gate.both (d := 80) fewMarks))))

theorem release_cases {a r l s : Prop} : ((a ∨ r) ∨ l) ∨ s ↔ a ∨ r ∨ (s ∨ l) := by tauto

def headDoom : Bit 100 (fun x => Control.headDoom x.seen) :=
  let gone : Gate 96 (fun x => x.seen.center.2.kind = .member ∧
      ((site none x).age.val = 0 ∨ Control.relief x.seen ∨ Control.cleared x.seen)) :=
    (Gate.and (d := 94) (atKind none .member).widen ((Gate.or (d := 92)
      (Gate.or (d := 90) (Gate.or (d := 81) (Num.eq (headIn none).age (Num.lit 0)).widen relief).widen
        lonely.widen) sided).rewrite (fun _ => release_cases))).widen
  Bit.ite retire.widen (value none).widen
    (Bit.ite (p := fun x => x.seen.center.2.kind = .member ∧
        ((site none x).age.val = 0 ∨ Control.relief x.seen ∨ Control.cleared x.seen))
      gone (Bit.pure false) (headIn none).doomed.widen)

namespace Lantern
open Control.Lantern
variable (k : Option Bool)

def signal (j : Spot) : Bit 62 (fun x => display k (atSite j x)) :=
  match k with
  | none => (cellIn j).dominant.widen
  | some g => ((cellIn j).growing g).widen

def encoded (m n : Bool) : Bit 68 (fun x => copy k x.seen.center.2 m n) :=
  Bit.ofGate (Num.eq (((((localIn none).growDepth m n).sub
    (Num.lit 1)).div (Num.lit (weight k))).mod (Num.lit 2)) (Num.lit 1))

def authorized (j : Bool) : Gate 88 (fun x => admits x.seen k j) :=
  let hit (m n : Bool) := Bit.eq (encoded k m n) (signal k (some j)).widen
  Gate.and (port j) (Gate.or
    (Gate.and (hit false false).widen
      (Gate.and (hit false true).widen (Gate.or (hit true false) (hit true true))))
    (Gate.and (hit true false).widen
      (Gate.and (hit true true).widen (Gate.or (hit false false) (hit false true))))).widen

def readValue : Bit 94 (fun x => physical x.seen k) :=
  Bit.ite grow.widen
    (Bit.ite (authorized k false).widen (signal k (some false)).widen
      (Bit.ite (authorized k true) (signal k (some true)).widen (signal k none).widen))
    (signal k none).widen

end Lantern

def growth (j : Bool) : Bit 94 (fun x => Control.keepGrow x.seen j) :=
  Lantern.readValue (some j)

def tone : Bit 94 (fun x => Control.keepTone x.seen) :=
  Lantern.readValue none

end
end Gacs.Paper.Uniform.Template.Protected
