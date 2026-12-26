module

public import Gacs.Paper.Uniform.Listen

/-! I → Upper.emit. Compute all six choices in pinWrite,
including both blind probes, the signed jump bit, directed
propagation and the old-center thaw countdown. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

abbrev pulse (x : Sample) := Control.pulseRead x.seen

def blind (j : Bool) : Gate 89 (fun x => blindPulse (pulse x) j) :=
  Gate.and (exposedAt j) (Gate.neg (adj j).yes.widen)

def disparity (j : Bool) : Gate 89 (fun x => discrepancy (rows (pulse x)) j) :=
  Gate.and (exposedAt j)
    (Gate.neg (Gate.or (commonAt none (some j)).widen (straddleAt none (some j)).widen))

def receiving (j : Bool) : Gate 86 (fun x => receives (rows (pulse x)) j) :=
  let l := (cellIn (some j)).frozen.abs
  Gate.and (pairAt j)
    (Gate.and
      (Gate.and (Signed.le (Signed.lit 1) l.widen) (Signed.lt l.widen (Signed.lit reach)))
      (directed (some j) j).widen)

structure FrostView (d : ℕ) (v : Sample → Frost) where
  pin : Signed d (fun x => (v x).pin.val)
  rise : Bit d (fun x => (v x).rise)
  keep : Num d (fun x => (v x).keep.val)

/-- The old marker is farther than `delta` from its tip. -/
def farOwn : Gate 74 (fun x => farPulse (pulse x).center.frozen) :=
  Gate.rewrite (p := fun x => (delta:ℤ) < |(pulse x).center.frozen.val|)
    (Num.widen (d := 66) (Signed.lt (d := 62) (Signed.lit delta) (cellIn none).frozen.abs.widen)) (by
    intro x
    change (delta:ℤ) < |(pulse x).center.frozen.val| ↔ delta < (pulse x).center.frozen.val.natAbs
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_lt)

def coolNear : FrostView 74 (fun x =>
    ⟨(thaw none (pulse x).center.frozen x.seen.center.2.thawWait).1,(pulse x).center.raise,
      (thaw none (pulse x).center.frozen x.seen.center.2.thawWait).2⟩) :=
  let w := (localIn none).thawWait
  let f := fires (fun x => x.seen.center.2.thawWait) (Bit.pure true) w
  let pin := Signed.ite f.yes (Signed.lit 0) (cellIn none).frozen.widen
  { pin := pin.widen.rename (by intro x; by_cases h : (waitStep true x.seen.center.2.thawWait).1 = true <;>
      simp only [thaw,h,ite_true] <;> rfl)
    rise := (localIn none).raise.widen
    keep := (tick (fun x => x.seen.center.2.thawWait) (Bit.pure true) w).widen }

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
def cooling : FrostView 76 (fun x => clearPulse (frost (pulse x).center x.seen.center.2.thawWait)) :=
  { pin := (Signed.ite farOwn (Signed.lit 0) coolNear.pin).rename
      (by intro x; by_cases h : farPulse (pulse x).center.frozen <;>
        simp only [clearPulse,frost,h,ite_true,ite_false] <;> rfl)
    rise := (localIn none).raise.widen.rename
      (by intro x; by_cases h : farPulse (pulse x).center.frozen <;>
        simp only [clearPulse,frost,h,ite_true,ite_false] <;> rfl)
    keep := (choose farOwn (Num.lit coolTime) coolNear.keep).rename
      (by intro x; by_cases h : farPulse (pulse x).center.frozen <;>
        simp only [clearPulse,frost,h,ite_true,ite_false] <;> rfl) }

/-- The center is short of support on this side in the low half of its March countdown. -/
def lacking (j : Bool) : Gate 78 (fun x => Control.lacks x.seen j) :=
  let m := (watchIn none).depth j
  let a := (headIn none).addr
  let low : Gate 71 (fun x => x.seen.center.2.marchWait.val ≤ pause) :=
    Num.widen (d := 64) (Num.le (d := 61) (localIn none).marchWait (Num.lit pause))
  let few : Gate 71 (fun x => (x.seen.center.2.depth j).val < healSpan) :=
    Num.lt (d := 68) m (Num.lit healSpan)
  let room : Signed 69 (fun x => Control.roomAt x.s x.seen.center.2.core.val.addr.val j) :=
    match j with
    | false => (a.add (Signed.lit 1)).widen
    | true => ((Signed.ofNat sizeQ).widen.sub a).widen
  Num.widen (d := 75) (Gate.and (d := 74) low.widen
    (Gate.and (d := 73) few.widen (Signed.lt (d := 69) (Signed.ofNat m.widen) room)))

/-- The own mark is empty after this call's clearing. -/
def bare : Gate 81 (fun x => (clearPulse (frost (pulse x).center x.seen.center.2.thawWait)).pin.val = 0) :=
  Signed.eq cooling.pin (Signed.lit 0)

def bracing : FrostView 90 (fun x => propped (Control.lackSide x.seen)
    (clearPulse (frost (pulse x).center x.seen.center.2.thawWait))) :=
  let l := (lacking false).widen (k := 84)
  let r := (lacking true).widen (k := 82)
  let mark := Signed.ite l (Signed.lit (-63)) (Signed.ite r (Signed.lit 63) (Signed.lit 0))
  let time := choose l (Num.lit coolTime) (choose r (Num.lit coolTime) cooling.keep.widen)
  { pin := (Signed.ite bare.widen mark cooling.pin.widen).widen.rename (by
      intro x
      unfold propped Control.lackSide
      by_cases z : (clearPulse (frost (pulse x).center x.seen.center.2.thawWait)).pin.val = 0 <;>
        by_cases a : Control.lacks x.seen false <;> by_cases b : Control.lacks x.seen true <;>
        simp [z,a,b,farMark,sign,reach,delta])
    rise := cooling.rise.widen.rename (by
      intro x
      exact congrArg Bool.toNat (propped_rise (Control.lackSide x.seen)
        (clearPulse (frost (pulse x).center x.seen.center.2.thawWait))).symm)
    keep := (choose bare.widen time cooling.keep.widen).widen.rename (by
      intro x
      unfold propped Control.lackSide
      by_cases z : (clearPulse (frost (pulse x).center x.seen.center.2.thawWait)).pin.val = 0 <;>
        by_cases a : Control.lacks x.seen false <;> by_cases b : Control.lacks x.seen true <;>
        simp [z,a,b,loaded]) }

variable {d : ℕ} {v : Sample → Frost}

def FrostView.rename {w : Sample → Frost} (a : FrostView d v) (e : ∀ x, v x = w x) :
    FrostView d w :=
  ⟨a.pin.rename (fun x => congrArg (fun z => z.pin.val) (e x)),
    a.rise.rename (fun x => congrArg (fun z => z.rise.toNat) (e x)),
    a.keep.rename (fun x => congrArg (fun z => z.keep.val) (e x))⟩

def relay (j : Bool) (z : FrostView (d+90) v) :
    FrostView (d+92) (fun x => if h : receives (rows (pulse x)) j then
      sendPulse (frost ((pulse x).side j) (loaded coolTime)) j h.2.1 else v x) :=
  let c := (receiving j).widen (k := d+90) (by omega)
  { pin := (Signed.ite c (((cellIn (some j)).frozen.add (Signed.lit (sign j))).widen (by omega))
      z.pin).rename (by intro x; split_ifs <;> rfl)
    rise := (Bit.ite c ((localIn (some j)).raise.widen (by omega)) z.rise).rename
      (by intro x; dsimp only; split_ifs <;> rfl)
    keep := (choose c (Num.lit coolTime) z.keep).rename (by intro x; split_ifs <;> rfl) }

/-- The left marker is usable and no usable right marker is strictly nearer its source. -/
def nearing : Gate 89 (fun x => leftNearer (rows (pulse x))) :=
  let l := (cellIn (some false)).frozen.abs
  let r := (cellIn (some true)).frozen.abs
  (Gate.and (d := 88) (receiving false).widen
    (Gate.implies (d := 85) (receiving true)
      (Signed.le (d := 82) l.widen r.widen))).rewrite (by
        intro x
        unfold leftNearer
        refine and_congr_right fun _ => imp_congr_right fun _ => ?_
        change |((rows (pulse x)).side false).frozen.val| ≤ |((rows (pulse x)).side true).frozen.val| ↔
          ((rows (pulse x)).side false).frozen.val.natAbs ≤ ((rows (pulse x)).side true).frozen.val.natAbs
        rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
        exact Int.ofNat_le)

def relayNear (z : FrostView (d+90) v) :
    FrostView (d+92) (fun x => if h : leftNearer (rows (pulse x)) then
      sendPulse (frost ((pulse x).side false) (loaded coolTime)) false h.1.2.1 else v x) :=
  let c := nearing.widen (k := d+90) (by omega)
  { pin := (Signed.ite c (((cellIn (some false)).frozen.add (Signed.lit (sign false))).widen (by omega))
      z.pin).rename (by intro x; split_ifs <;> rfl)
    rise := (Bit.ite c ((localIn (some false)).raise.widen (by omega)) z.rise).rename
      (by intro x; dsimp only; split_ifs <;> rfl)
    keep := (choose c (Num.lit coolTime) z.keep).rename (by intro x; split_ifs <;> rfl) }

def signal {p : Sample → Prop} [DecidablePred p] (j : Bool)
    (c : Gate 89 p) (z : FrostView (d+90) v) :
    FrostView (d+92) (fun x => if p x then freshPulse j (ask (pulse x) j) else v x) :=
  let t := c.widen (k := d+90) (by omega)
  { pin := (Signed.ite t (Signed.lit (sign j)) z.pin).rename (by intro x; split_ifs <;> rfl)
    rise := (Bit.ite t ((pulseUp j).widen (by omega)) z.rise).rename
      (by intro x; dsimp only; split_ifs <;> rfl)
    keep := (choose t (Num.lit coolTime) z.keep).rename (by intro x; split_ifs <;> rfl) }

def freeze : FrostView 102 (fun x => Control.freezeStep x.seen) :=
  (signal false (blind false) (signal true (blind true)
    (signal false (disparity false) (signal true (disparity true)
      (relayNear (relay true bracing)))))).rename (fun x => (Control.freeze_split x.seen).symm)

/- §§14.23 and 17.2. The permission meter is read from the
masked old member. A nonmember contributes no elapsed reads. -/
namespace Pressure

def meter (i : Spot) : Num 68 (fun x => (Control.meter (atSite i x)).val) :=
  (choose (p := fun x => (atSite i x).kind = .member) (atKind i .member)
    (localIn i).syncWait.widen (Num.lit 0)).rename (fun x =>
      (apply_ite (fun q : Control.Gate.Timer => q.val) ((atSite i x).kind = .member)
        (atSite i x).syncWait 0).symm)

def height (i : Spot) : Num 61 (fun x => Fourteen.height (site i x).frozen) :=
  (cellIn i).frozen.abs.toNat.rename (by intro x; rw [← Int.natCast_natAbs,Int.toNat_natCast]; rfl)

def supported (j : Bool) : Gate 91 (fun x => Control.Gate.witness x.seen j) :=
  Gate.and (adj j).yes.widen (Gate.and (disparity j)
    (Gate.and (matched j).widen
      (Gate.and (watchIn none).decaying.no.widen (Gate.and (watchIn (some j)).decaying.no.widen
        (Gate.and (timerIn none).dying.no.widen (Gate.and (timerIn (some j)).dying.no.widen
          (Gate.and (Num.lt (Num.lit delta) ((watchIn none).depth (!j)).widen)
            (Num.lt (Num.lit delta) ((watchIn (some j)).depth j).widen))))))))

def signed (j : Bool) : Gate 96 (fun x =>
    Control.Gate.bears x.seen (Control.slots x.seen) j) :=
  Gate.and (directed none j).widen (Gate.or
    (Gate.and (Num.eq (height none).widen (Num.lit 1))
      (Gate.and (Bit.eq (localIn none).raise.widen (pulseUp j).widen) (supported j)))
    (Gate.and (receiving j).widen
      (Gate.and (Num.eq (height none).widen ((height (some j)).add (Num.lit 1)).widen)
        (Gate.and (Bit.eq (localIn none).raise.widen (localIn (some j)).raise.widen)
          (Num.lt (Num.lit 0) (meter (some j)).widen)))))

def eligible : Gate 109 (fun x => Control.Gate.eligible x.seen (Control.slots x.seen)) :=
  let h := Signed.eq (cellIn none).frozen.widen freeze.pin
  let c := h.rewrite (q := fun x => (site none x).frozen = (Control.freezeStep x.seen).pin)
    (fun _ => Subtype.ext_iff.symm)
  Gate.and (atKind none .member).widen
    (Gate.and c (Gate.and (Bit.eq (localIn none).raise.widen freeze.rise)
      (Gate.either (fun j => (signed j).widen))))

def permitted : Gate 110 (fun x => Control.permitted x.seen) :=
  Gate.and eligible
    (Gate.and (Num.eq (meter none).widen (Num.lit Control.Gate.limit))
      (Gate.either (fun j => Gate.and (directed none j).widen
        (Num.eq (meter (some (!j))).widen (Num.lit Control.Gate.limit)))))

def next : Num 111 (fun x => (Control.syncClock x.seen).val) :=
  let k := (Num.lit Control.Gate.limit).min ((meter none).add (Num.lit 1))
  (choose eligible k.widen (Num.lit 0)).rename (by
    intro x; simp only [Control.syncClock,Control.Gate.clock,Control.Gate.charge,decide_eq_true_eq]
    split_ifs <;> rfl)

end Pressure

def rephase : Num 113 (fun x => (Control.rephase x.seen).val) :=
  (choose (Gate.and correct.widen Pressure.permitted) correctAge.widen (headIn none).age.widen).rename
    (by intro x; rw [Control.rephase]; split_ifs <;> first | rfl | tauto)

def newAge : Num 115 (fun x => (Control.ageOut x.seen).val) :=
  (choose (Gate.and (atKind none .member).widen (held none).widen)
    rephase marchAge.widen).rename (by
      intro x; rw [Control.ageOut]; split_ifs <;> first | rfl | contradiction)

end
end Gacs.Paper.Uniform.Template

