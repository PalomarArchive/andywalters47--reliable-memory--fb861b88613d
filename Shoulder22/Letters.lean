module

public import Shoulder22.Ballot
public import Shoulder22.Retain

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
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
theorem beforeCompute (j : MachineStage g) (date : s+200000*j.s.high=b)
    (short : q ≤ b+1300*halfRead j.s) : q < s+(j.s.compute:Time)*j.s.low := by
  have fee := Recent.computeFee j
  have size := Blank.room j
  have pos := Damage.positive j.s
  rify at fee size pos date short ⊢
  linarith only [fee,size,pos,date,short]

namespace Route
variable (route : Route j e c X z x b)
include route

theorem resetDate : ∃ s, s+200000*j.s.high=b := by
  have gap := route.gap
  have due : 200000*j.s.high ≤ b := by
    have size := Blank.room j
    rify at gap size ⊢
    linarith only [gap,size,NNReal.coe_nonneg c,NNReal.coe_nonneg j.s.high]
  obtain ⟨s,eq⟩ := exists_add_of_le due
  exact ⟨s,(add_comm _ _).trans eq.symm⟩

theorem noWrite (short : e.v ≤ b+1300*halfRead j.s)
    (safe : ¬Premature j e c z b)
    (stamp : a+584*halfRead j.s=b) (jump : w=a+halfRead j.s)
    (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (inside : Stage.inside j.s (Caller.offset j.s f k) 1000000000000000)
    (clear : j.cleanStrip e.x (Caller.offset j.s f k) 1000000000000000 c e.v)
    (ed : Edition (g:=g) j e.x (Caller.offset j.s f k) (a+2*j.s.high) w e.v) :
    let i := Caller.offset j.s f k
    let y := pitch j e.x i
    let d := Scalar.rail j.s f
    ∀ v ∈ Set.Ioc w e.v, switch j.h y v →
      ∀ q, w ≤ q → PhysicalRead j.A y q v → q+j.s.low/4 ≤ v →
      belonging j.A e.x y q → j.s.compute ≤ posAge j y q →
      digit j y v Slot.util d = digit j y q Slot.util d := by
  intro i y d v atV acted q first read lag member high
  have endAt := read.before.le.trans atV.2
  have late : b ≤ q := by
    by_contra! early
    refine route.owner.1.2 y q early ?_ member
    rw [mul_assoc]
    change b ≤ q+600*halfRead j.s
    rify at stamp jump first ⊢
    linarith only [stamp,jump,first,NNReal.coe_nonneg (halfRead j.s)]
  have after : z+100000000000000*j.s.high < q := by
    by_contra! before
    obtain ⟨s,date⟩ := route.resetDate
    have soon := beforeCompute j date (endAt.trans short)
    have site : i < j.s.Q := Scalar.inside (Ribbon.receiver305 g).scale f k
    have paid := route.meter date endAt soon before inside clear site (le_self_add.trans
      (date.le.trans late)) (by simp [arrives,i]) member
    exact (paid.trans_lt soon).not_ge (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high) zero_le) _)
  by_contra changed
  exact safe ⟨a,w,f,k,q,v,stamp,jump,inside,clear,ed,after,late,atV,acted,read,lag,member,
    high,changed,dangerous e i d read member.2 changed⟩

theorem short (near : b ≤ z+2000000*j.s.high) (limit : e.v ≤ b+1300*halfRead j.s)
    (safe : ¬Premature j e c z b) : sealedRead (g:=g) j e := by
  intro scar fits
  have shield := route.collar fits
  obtain ⟨a,w,dye,date,jump,seed⟩ := route.ballot near limit scar
  have letters : Duet.Letters (g:=g) j e.x e.v (inkAt j e.x w) scar := by
    intro f away k i
    have ed := edition limit seed shield f k away
    have site : i < j.s.Q := Scalar.inside (Ribbon.receiver305 g).scale f k
    have past : a+j.s.high < w := (add_le_add_right
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt seed.ready
    have stock := ((seed.voted i site).1.1 w past le_rfl).1
    obtain ⟨inside,clear⟩ := shield.2 f away k
    have held := retain ed ⟨stock.live,stock.former⟩ (Scalar.rail j.s f)
      (route.noWrite limit safe date jump f k inside clear ed)
    exact held.trans (seed.ink f away k)
  have near : b ≤ a+1300*halfRead j.s :=
    seed.quote.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact from_vote route.owner seed.ready near seed.stop seed.seen letters
end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
