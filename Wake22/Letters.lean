module

public import Wake22.Keep
public import Wake22.Stock
public import Wake22.Price

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wake
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Shoulder (digit)

/-- A physical step at the actual symbol. The exclusion can use the
    entire Edition and phase information before projecting the change. -/
def Guard (j : MachineStage g) (e : j.New) (c b : Time) : Prop :=
  ∀ (a w : Time) (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree),
    let i := Caller.offset j.s f k
    let y := pitch j e.x i
    let d := Scalar.rail j.s f
    a+584*halfRead j.s=b → w = a+halfRead j.s → i < j.s.Q →
    Stage.inside j.s i 1000000000000000 → j.cleanStrip e.x i 1000000000000000 c e.v →
    Edition (g:=g) j e.x i (a+2*j.s.high) w e.v →
    ∀ q r, b ≤ q → r ≤ e.v → switch j.h y r → PhysicalRead j.A y q r →
      belonging j.A e.x y q → j.s.compute ≤ posAge j y q → posAge j y q < limit j.s →
      (digit j y r Slot.hold d ≠ digit j y q Slot.hold d ∨
       digit j y r Slot.util d ≠ digit j y q Slot.util d) → False

theorem guarded (route : Shoulder.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high) (no : ¬Active j e c b) : Guard j e c b := by
  intro a w f k i y d date jump site inside safe ed q r lo stop fire step mem start endAt changed
  have fee := price route ed date near site inside safe lo (step.before.le.trans stop) mem start endAt
  exact no ⟨f,k,q,r,inside,safe,fire,stop,step,lo,mem,start,endAt,changed,fee⟩

/-- Recovery at the final read needs the protected physical exclusion
    only, with no cap on the elapsed time or later damage date. -/
theorem execute (route : Shoulder.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high) (source : ResetSource j e.x)
    (room : b+1300*halfRead j.s ≤ e.v) (secure : Guard j e c b) :
    sealedRead (g:=g) j e := by
  intro scar fits
  have shield := route.collar fits
  obtain ⟨p₀,p,a,w,dye,stamp,jump,start,time,stop,row⟩ := route.longEarlier source room near
  obtain ⟨u,studio,_⟩ := row.execute
  have seed : Cone.BallotAt j e.x b c e.v a w dye scar := by
    refine ⟨start,row.ready,?_,time,stop,row.voted,row.seen,row.ink⟩
    rw [jump]
    exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 500)) _
  have letters : Duet.Letters (g:=g) j e.x e.v (inkAt j e.x w) scar := by
    intro f away k i
    have ed := route.longEdition seed shield f k away
    have site : i < j.s.Q := Scalar.inside (Ribbon.receiver305 g).scale f k
    have initial := Twin.installed studio site (Scalar.rail j.s f)
    have stock := ((row.voted i site).1.1 w row.past le_rfl).1
    obtain ⟨inside,safe⟩ := shield.2 f away k
    refine Eq.trans (keep ed ⟨stock.live,stock.former⟩ _ initial ?_) (seed.ink f away k)
    intro q r first last fire step member
    have lo : b ≤ q := by
      by_contra! early
      refine route.owner.1.2 _ q early ?_ member
      rw [mul_assoc]
      change b ≤ q+600*halfRead j.s
      rify at stamp jump first ⊢
      linarith only [stamp,jump,first,NNReal.coe_nonneg (halfRead j.s)]
    exact secure a w f k stamp jump site inside safe ed q r lo last fire step member
  have near : b ≤ a+1300*halfRead j.s :=
    seed.quote.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact from_vote route.owner seed.ready near seed.stop seed.seen letters

end
end Gacs.Paper.Frontier.Cradle.Glass.Wake
