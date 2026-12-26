module

public import Gacs.Paper.Uniform.LiveLaneTerm23
public import Gacs.Paper.Uniform.LiveReceive23

@[expose] public section

/- The wide commands: four lanes of traffic and the bank twin. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable (m : ℕ)

variable {m}
variable {sign : Sample → Bool → Bool} (sf : ∀ j, Flag m 92 (fun x => sign x j))

abbrev emptyB (sign : Sample → Bool → Bool) (j : Bool) (x : Sample) : Bool :=
  (Old x).latch.receiving && (resetB x || (listenB x && (!(sign x j) || (hitB m (!j) x && !(passB m (!j) true x)))))
abbrev fullB (sign : Sample → Bool → Bool) (j : Bool) (x : Sample) : Bool :=
  (Old x).latch.receiving && (!(resetB x) && (listenB x && (sign x j && (hitB m (!j) x && passB m (!j) true x))))

def emptyF (j : Bool) : Flag m 124 (emptyB (m := m) sign j) :=
  let h := (hitF m (!j)).widen (e := 114)
  let p := Flag.neg ((passF m (!j) true).widen (e := 112))
  let a := Flag.both h (p.widen (e := 114))
  let b := Flag.either (Flag.neg ((sf j).widen (e := 114))) a
  let c := Flag.both ((listenF m).widen (e := 117)) (b.widen (e := 117))
  let d := Flag.either ((resetF m).widen (e := 118)) c
  (Flag.both ((recvF (m := m)).widen (e := 120)) d).widen
def fullF (j : Bool) : Flag m 124 (fullB (m := m) sign j) :=
  let a := Flag.both ((hitF m (!j)).widen (e := 114)) ((passF m (!j) true).widen (e := 114))
  let b := Flag.both ((sf j).widen (e := 115)) a
  let c := Flag.both ((listenF m).widen (e := 116)) b
  let d := Flag.both ((Flag.neg ((resetF m).widen (e := 100))).widen (e := 117)) c
  (Flag.both ((recvF (m := m)).widen (e := 118)) d).widen

abbrev moved (j : Bool) (x : Sample) (o : Orders) : Orders :=
  (o.pair (Slot.retrieved j) (some j) (track (!j) (laneB (!j) true x) .util)).pair
    (Slot.received j) (some j) (track (!j) (laneB (!j) true x) .pay)

theorem bank_eq (x : Sample) (j : Bool) (o : Orders) :
    Deck23.bank x.s (V x) (sign x) (resetB x) (listenB x) o j =
      if emptyB (m := m) sign j x = true then Deck23.zero o j else
      if fullB (m := m) sign j x = true then moved j x o else o := by
  unfold Deck23.bank emptyB fullB
  rw [call_eq,tap_eq m]
  change (if (!(Old x).latch.receiving) = true then _ else _) = _
  cases (Old x).latch.receiving <;> cases resetB x <;> cases listenB x <;> cases sign x j <;>
    cases hitB m (!j) x <;> simp only [Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,
      Bool.true_or,Bool.false_or,Bool.or_false,Bool.false_eq_true,↓reduceIte]
  unfold Deck23.wide
  rw [landed m,landedPay m]
  cases passB m (!j) true x
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Pace23.tapPair]; rfl
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,Pace23.tapPair,Bool.not_not]

def bankF {d : ℕ} (hd : 124 ≤ d) {v : Sample → Orders} (o : Wiring m (d+3) v) (j : Bool) :
    Wiring m (d+7) (fun x => Deck23.bank x.s (V x) (sign x) (resetB x) (listenB x) (v x) j) :=
  let zero := (o.fill (d := d+2) (Slot.retrieved j) false).fill (d := d+2) (Slot.received j) false
  let one := Wiring.transfer (Slot.retrieved j) j ((Fit23.boxF m (!j) true .util).widen (by omega : 92 ≤ d+1)) o
  let two := Wiring.transfer (Slot.received j) j ((Fit23.boxF m (!j) true .pay).widen (by omega : 92 ≤ d+1)) one
  let rest := Wiring.choose ((Flag.yes (fullF sf j)).widen (by omega : 124 ≤ d+3)) two o
  (Wiring.choose ((Flag.yes (emptyF sf j)).widen (by omega : 124 ≤ d+5)) (zero.widen (by omega)) rest).rename
    (fun x => (bank_eq (m := m) x j (v x)).symm)

/-- First command stage of a guarded call: traffic, then both banks when a member is before Compute. -/
def stageOps (sign : Sample → Bool → Bool) (x : Sample) : Orders :=
  let o := Deck23.lanes x.s (V x) {}
  if (current x).head.member && decide (T x < x.s.compute) then
    Deck23.bank x.s (V x) (sign x) (resetB x) (listenB x)
      (Deck23.bank x.s (V x) (sign x) (resetB x) (listenB x) o false) true
  else o

def stageF : Wiring m 146 (stageOps sign) :=
  let o := lanesF m
  let g := Flag.both ((Access.member m).widen (e := 143))
    ((Test.flag ((Access.age m).lt ((Form.use compute : Form m 1 (fun x => x.s.compute)).widen))).widen (e := 143))
  (Wiring.choose (Flag.yes g) (bankF (d := 137) sf (by decide) (bankF (d := 133) sf (by decide) o false) true) (o.widen (e := 144))).rename
    (by intro x; rfl)

def wholeStage : Wiring m 146 (fun x => Deck23.stage x.s (V x)) := (stageF (heardF m)).rename (fun _ => rfl)

end
end Gacs.Paper.Uniform.Live.Fit23
