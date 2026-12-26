module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineLine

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


namespace Spine

variable {y : ℤ}

/-- Paid pair at any physical coordinate, allowing both orientations.
Only the two histories at the two actual sites are required. -/
theorem giftHeld (tests : FrontTests j.A x u t)
    (other : FrontTests j.A (near j.A x D) u t)
    (got : received j.A x u v D) (l : MemberRun j.A x v t)
    (r : MemberRun j.A (near j.A x D) v t) :
    j.contact x D t := by
  have f := Sprout.funds j
  have pos (x : ℤ) : Seventeen.baseAt j.A x 0 = x := by simp [Seventeen.baseAt]
  have step (x : ℤ) : Seventeen.baseAt j.A x (0+1) = near j.A x true := by
    rw [←Seventeen.forward_site,pos]
  cases D
  · let y := near j.A x false
    have yy : Seventeen.baseAt j.A y 0 = near j.A x false := pos _
    have xy : Seventeen.baseAt j.A y (0+1) = x := by
      rw [step]; exact opposite_pitch j x false
    have lc : MemberRun j.A (Seventeen.baseAt j.A y 0) v t := by rwa [yy]
    have rc : MemberRun j.A (Seventeen.baseAt j.A y (0+1)) v t := by rwa [xy]
    obtain ⟨_,_,meet,L,M⟩ := j.grant_open (b:=t) (o:=y) (i:=0) f lc.first
      (by rwa [yy]) (by rwa [xy]) (Or.inr (by rwa [xy]))
    have w := (j.clocks f lc rc meet (L lc) (M rc)).kept meet
    unfold Seventeen.joint Seventeen.row at w
    rw [yy,xy] at w
    exact Thirteen.swap _ _ _ w
  · have lc : MemberRun j.A (Seventeen.baseAt j.A x 0) v t := by rwa [pos]
    have rc : MemberRun j.A (Seventeen.baseAt j.A x (0+1)) v t := by rwa [step]
    obtain ⟨_,_,meet,L,M⟩ := j.grant_open (b:=t) (o:=x) (i:=0) f lc.first
      (by rwa [pos]) (by rwa [step]) (Or.inl (by rwa [pos]))
    have w := (j.clocks f lc rc meet (L lc) (M rc)).kept meet
    unfold Seventeen.joint Seventeen.row at w
    rw [pos,step] at w
    exact w

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

