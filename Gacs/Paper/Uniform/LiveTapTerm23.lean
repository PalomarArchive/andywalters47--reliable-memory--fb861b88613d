module

public import Gacs.Paper.Uniform.LivePaceMove23
public import Gacs.Paper.Uniform.LiveDeck23

@[expose] public section

/- Tap and wide bank as literal terms. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable (m : ℕ)

abbrev V (x : Sample) := looks (input x)
theorem call_eq (x : Sample) (j : Bool) : Deck23.call x.s (V x) j = Pace23.physical x.s (pre x) (!j) true := rfl

theorem index_target (k land : Bool) (x : Sample) :
    (Pace23.advance (G x) (pre x) k land).index.target = indexB m k land x := by
  rw [advance_eq m]
  split
  · rename_i h
    have : (current x).head.addr = (indexB m k land x : ℤ) := by
      simp only [bornB,Bool.and_eq_true,beq_iff_eq] at h; exact h.2
    simp only [Pace23.born,issued]; omega
  split
  · rename_i h
    have a : soundB m k land .newborn x = true := by
      unfold passB at h; rw [Bool.and_eq_true,Bool.and_eq_true] at h; exact h.1.1
    have b : (portAt k land true x).isSome = true := by
      simp only [soundB,Bool.and_eq_true] at a
      have := a.1
      unfold peerAt at this
      cases q : portAt k land true x <;> simp_all
    simp only [indexB,a,b,↓reduceIte]
    cases leg (!k) x <;> rfl
  · rfl

abbrev hitB (k : Bool) (x : Sample) : Bool :=
  Pace23.ready (G x) (pre x) k true && ((current x).head.member && (current x).head.addr == (indexB m k true x : ℤ))
def hitF (k : Bool) : Flag m 113 (hitB m k) :=
  Flag.both ((readyF m k true).widen (e := 112)) (Flag.both ((Access.member m).widen (e := 111))
    ((atSlot (d := 40) ((indexF m k true).widen)).widen (e := 111)))

theorem tap_eq (k : Bool) (x : Sample) : (Pace23.physical x.s (pre x) k true).tap =
    if hitB m k x = true then some (Pace23.advance (G x) (pre x) k true) else none := by
  unfold Pace23.physical Pace23.step hitB
  dsimp only
  by_cases r : Pace23.ready (atLevel x.s) (pre x) k true = true
  · rw [ite_eq_left r]
    have r' : Pace23.ready (G x) (pre x) k true = true := r
    rw [r']
    dsimp only
    rw [show (Pace23.advance (atLevel x.s) (pre x) k true).index.target = indexB m k true x from index_target m k true x]
    rfl
  · rw [ite_eq_right r]
    have r' : Pace23.ready (G x) (pre x) k true = false := Bool.eq_false_iff.mpr r
    rw [r']; rfl

/-- On a landing lane nothing is born, so a tap is a pass or a blank. -/
theorem landed (k : Bool) (x : Sample) : (Pace23.advance (G x) (pre x) k true).data =
    if passB m k true x = true then
      .move (stamped (leg (!k) x) (dat m k true .util x)) (track k (laneB k true x) .util) else .clear := by
  rw [advance_eq m]
  have : bornB m k true x = false := by simp [bornB]
  rw [this]; simp only [Bool.false_eq_true,↓reduceIte]; split <;> rfl
theorem landedPay (k : Bool) (x : Sample) : (Pace23.advance (G x) (pre x) k true).pay =
    if passB m k true x = true then
      .move (stamped (leg (!k) x) (dat m k true .pay x)) (track k (laneB k true x) .pay) else .clear := by
  rw [advance_eq m]
  have : bornB m k true x = false := by simp [bornB]
  rw [this]; simp only [Bool.false_eq_true,↓reduceIte]; split <;> rfl

variable {sign : Sample → Bool → Bool} (sf : ∀ j, Flag m 150 (fun x => sign x j))
abbrev tapS (sign : Sample → Bool → Bool) (x : Sample) : Seal23.Tap := Deck23.tap x.s (V x) (sign x)

def digitF (j hi : Bool) : Flag m 95 (fun x =>
    ((V x).side j).old.narrow (Slot.box (track (!j) (laneB (!j) true x) .util) hi)) :=
  let r (l : Bool) : Flag m 67 (fun x => ((V x).side j).old.narrow (Slot.box (track (!j) l .util) hi)) :=
    Access.tap m (some j) ⟨Slot.box (track (!j) l .util) hi,by cases j <;> cases l <;> cases hi <;> decide⟩
  (Flag.choose (Flag.yes ((laneF' m (!j) true).widen (e := 93))) ((r true).widen (e := 93)) ((r false).widen (e := 93))).change
    (by intro x _; dsimp only; generalize laneB (!j) true x = b; cases b <;> rfl)

def tapCode : TapCode m (tapS sign) := by
  have eq (x : Sample) (j : Bool) : tapS sign x j = if sign x j = true then
      (if hitB m (!j) x = true then some (Deck23.carry (V x) j (Pace23.advance (G x) (pre x) (!j) true).data) else none)
      else some ⟨false,false,false⟩ := by
    unfold tapS Deck23.tap; rw [call_eq,tap_eq m]; split <;> [split <;> rfl; rfl]
  have part (g : Seal23.Pair → Bool) (z : g ⟨false,false,false⟩ = false)
      (w : ∀ j, Flag m 101 (fun x => g (Deck23.carry (V x) j (.move (stamped (leg (!(!j)) x) (dat m (!j) true .util x))
        (track (!j) (laneB (!j) true x) .util))))) (j : Bool) :
      Flag m 160 (fun x => g ((tapS sign x j).getD default)) :=
    (Flag.both (sf j) ((Flag.both ((hitF m (!j)).widen (e := 149)) ((Flag.both (passF m (!j) true) (w j)).widen (e := 149))))).widen.change (by
      intro x _
      dsimp only
      rw [eq,landed m]
      cases sign x j <;> cases hitB m (!j) x <;> cases passB m (!j) true x <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,Option.getD_none,Option.getD_some,Bool.toNat_false,Deck23.carry]
      all_goals (change _ = (g ⟨false,false,false⟩).toNat; rw [z]; rfl))
  refine ⟨?_,part _ rfl ?_,part _ rfl ?_,part _ rfl ?_⟩
  · intro j
    exact (Flag.either (Flag.neg ((sf j).widen (e := 151))) ((hitF m (!j)).widen (e := 152))).widen.change (by
      intro x _; dsimp only; rw [eq]; cases sign x j <;> cases hitB m (!j) x <;> rfl)
  · intro j; exact (digitF m j false).widen
  · intro j; exact (digitF m j true).widen
  · intro j; exact (decoF m (!j) (up m (!j) true .util).tag).adj.widen


/-- The tap filter: my own old landing bit of the lane that feeds side j. -/
abbrev heardB (x : Sample) : Bool → Bool := Deck23.heard (V x)
def heardF (j : Bool) : Flag m 92 (fun x => heardB x j) :=
  let p := mineF m (!j) true .age
  ((Packet.widen p (e := 90)).any (fun _ => Stamp.adj) (p.tag.adj.widen (e := 90))).change (by intro x _; rfl)
abbrev realTap (x : Sample) : Seal23.Tap := Deck23.tap x.s (V x) (heardB x)
def wholeTap : TapCode m realTap := tapCode m (fun j => (heardF m j).widen)

end
end Gacs.Paper.Uniform.Live.Fit23
