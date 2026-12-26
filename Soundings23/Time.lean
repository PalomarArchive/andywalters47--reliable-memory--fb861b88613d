module

public import Soundings23.PeakPrice23
public import Soundings23.BindPeak

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ} {e : j.New} {D : Bool}


theorem firstPrice (init : j.startBirth) (e : j.New)
    (p : j.RecoveryWindow) (s : Six.Schedule p)
    (base : p.a = p.u)
    (guard : Harbor.nearGuard j p.y p.a)
    (side : p.y = Ten.shift e.x (!D) j.s.next.B)
    (reach : j.reach p.y x) (hit : j.h x z ∈ j.L.L.bad)
    (start : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (low : e.a < z+3*j.s.high)
    (signal : armSignal j e D T y)
    (prev : ∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h p.y c)
    (owners : ∀ X b, LastOwner (g:=g) j p.y X b T → b < z+2000018*j.s.high) :
    e.a+3*j.s.high ≤ p.u ∧ e.v+1000000000000000000000000000000*halfRead j.s < p.u+j.s.next.high := by
  have a := summitBill p s base guard reach hit start after
  obtain ⟨before,near,mem,_⟩ := signal
  rw [←side] at mem
  have wide := Span.wide j
  have pos := Damage.positive j.s
  have high := Thrust.positive j
  have maxAge : T ≤ s.summit+1000000000000000000000000000*halfRead j.s := by
    rcases le_total T s.summit with earlier | later
    · exact earlier.trans le_self_add
    have adj : |p.y-e.x| ≤ (j.s.next.B:ℤ) := by rw [side];cases D <;> simp [Ten.shift]
    have price := passage_room j.s (Assembly.receiver.room g)
    have stop : e.v ≤ e.a+2*j.s.next.high := e.soon
    have whole : j.protectedBand p.y e.a e.a T := by
      apply j.flank_watch e.wideAt adj
      · rify at price wide pos ⊢;linarith only [price,wide,pos]
      rify at stop before price wide pos ⊢;linarith only [stop,before,price,wide,pos]
    have strike : j.strike p.y e.a T x z :=
      ⟨reach,low,le_self_add.trans (after.trans (later.trans le_self_add)),hit⟩
    have dry : j.clearBand p.y (z+18*j.s.high) T := by
      intro w hr q l u bad
      have left : e.a < q+3*j.s.high := by rify at l low pos ⊢;linarith only [l,low,pos]
      have soon := (j.near_hit whole strike ⟨hr,left,u,bad⟩).2.1
      rify at soon l;linarith only [soon,l]
    exact summitPrice init p s start after dry mem
      (fun c h k => prev c h (le_self_add.trans k) (k.trans before.le)) owners
  have gap := e.late
  change e.a+j.s.next.high < e.v at gap
  rify at a maxAge near gap high wide pos ⊢
  constructor <;> linarith only [a,maxAge,near,high,gap,wide,pos]
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
