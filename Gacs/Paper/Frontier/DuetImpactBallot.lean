module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactBack

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- Use the old input itself when the strike was early.
Otherwise move the input back along its protected lifetime,
far enough to pay for all preceding reads. -/
theorem source (peak : Peak (g:=g) j o t q i n)
    (init : j.startBirth) (birth : j.startNear o t) (cap : captures j.r j.h o t)
    (hit : hitAt j.s j.L j.h o 0 false y z) :
    ∃ p ≤ t, p ≤ q+5000000000*j.s.high ∧ q ≤ p+1400*(j.s.Q:Time)*j.s.high ∧
      (p+100*(j.s.Q:Time)*j.s.high ≤ z ∨ z+1200*(j.s.Q:Time)*j.s.high < p) ∧
      ∃ x, Twelve.colony x (atCell j.A ⟨x,p⟩).toHead = o ∧
        Mature (atCell j.A ⟨x,p⟩) (768*j.s.Q) := by
  obtain ⟨m,near,v,stop,hi,lo,live,no,age,base⟩ := conversion init birth cap peak
  have late := peak.lag init birth cap hit
  have pos := positive j
  have wide := width j
  rcases le_or_gt v (z+1200*(j.s.Q:Time)*j.s.high) with pre|later
  · rw [mul_assoc] at late pre
    obtain ⟨p,h⟩ := exists_add_of_le (show 1300*(j.s.Q:Time)*j.s.high ≤ v by
      rw [mul_assoc];rify at late lo wide pos ⊢;linarith only [late,lo,wide,pos])
    have pay : p+1300*(j.s.Q:Time)*j.s.high = v := (add_comm _ _).trans h.symm
    have under := le_self_add.trans pay.le
    refine ⟨p,under.trans stop,under.trans hi,?_,.inl ?_,pitch j o m,
      peak.zone.back near stop ?_ pay live no age base⟩
    · rw [mul_assoc] at pay ⊢
      rify at lo pay wide pos ⊢;linarith only [lo,pay,wide,pos]
    · rw [mul_assoc] at pay ⊢
      rify at pre pay ⊢;linarith only [pre,pay]
    rw [mul_assoc] at pay
    rify at late lo pay wide pos ⊢;linarith only [late,lo,pay,wide,pos]
  refine ⟨v,stop,hi,?_,.inr later,pitch j o m,base,live,no,age.ge.trans (Nat.le_add_right _ _)⟩
  rw [mul_assoc]
  rify at lo wide pos ⊢;linarith only [lo,wide,pos]

theorem ballot : Ballot := by
  intro g j o y t z q i n init birth cap hit peak
  obtain ⟨p,stop,hi,lo,gap,x,base,old⟩ := source peak init birth cap hit
  have late := peak.lag init birth cap hit
  have pos := positive j
  have wide := width j
  rw [mul_assoc] at late lo
  obtain ⟨a,h⟩ := exists_add_of_le (show 933*((j.s.Q:Time)*j.s.high) ≤ p by
    rify at late lo wide pos ⊢;linarith only [late,lo,wide,pos])
  let w := a+400*(j.s.Q:Time)*j.s.high
  have pay : w+533*((j.s.Q:Time)*j.s.high) = p := by unfold w;rw [h];ring
  have date : w+oldLag j.s j.s.Q = p := by
    unfold oldLag;rw [←pay];ring
  have floor : 2*j.s.high ≤ a := by
    rify at late lo h wide pos ⊢;linarith only [late,lo,h,wide,pos]
  have ready : a+267*j.s.high < w := by
    unfold w;rw [mul_assoc]
    rify at wide pos ⊢;linarith only [wide,pos]
  have span : p ≤ a+reachSpan j.s := by
    unfold reachSpan;rw [mul_assoc]
    rify at wide pos h ⊢;linarith only [wide,pos,h]
  refine ⟨a,w,(atCell j.A ⟨x,p⟩).color,floor,rfl,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    rify at pay hi pos wide ⊢;linarith only [pay,hi,pos,wide]
  · rw [mul_assoc]
    rify at pay lo pos wide ⊢;linarith only [pay,lo,pos,wide]
  · rcases gap with left|right
    · left;rw [mul_assoc] at left ⊢;rify at pay left wide pos ⊢;linarith only [pay,left,wide,pos]
    right;rw [mul_assoc] at right ⊢;rify at pay right wide pos ⊢;linarith only [pay,right,wide,pos]
  rcases gap with left|right
  · have prior : p+20*j.s.high ≤ z := by
      rw [mul_assoc] at left
      rify at left wide pos ⊢;linarith only [left,wide,pos]
    have cover : Cradle.Splice.Survey j o a p := fun k site =>
      ⟨beforeDry birth hit prior k site,floor,span⟩
    exact Cradle.Splice.dated j (Sprout.funds j) cover base old ready date
  have after : z+20*j.s.high ≤ a := by
    rw [mul_assoc] at right
    rify at right wide pos h ⊢;linarith only [right,wide,pos,h]
  exact paidDated j (Sprout.funds j) (post birth hit stop after span) base old ready date
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

