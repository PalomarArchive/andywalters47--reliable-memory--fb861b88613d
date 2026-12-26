module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactAisle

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

theorem Poll.edition (P : Poll (g:=g) j o z q a w dye)
    (clear : FirstShield (g:=g) j o t scar) (peak : Peak (g:=g) j o t q i n)
    (cap : captures j.r j.h o t)
    (f : Scalar.Symbols j.s) (away : Twenty.outside scar f.val)
    (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    Edition (g:=g) j o (Caller.offset j.s f k) (a+2*j.s.high) w t := by
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k (clear.2 f away k).1
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  refine ⟨left,right,row,P.aisle clear peak f away k,?_,?_,fun l site => (P.vote l site).2⟩
  · rw [←P.warm]
    exact add_le_add le_self_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le)
  exact fun _ near _ r => peak.missing (protectedSide clear f away k) near (P.cut.trans r)

/-- A clean collar with the last-stock bound protects against vacancy,
a foreign member and another germ writing in this digit. -/
theorem unexposed (ed : Edition (g:=g) j o m a w t)
    (date : v ∈ Set.Ioc w t) (read : PhysicalRead j.A (pitch j o m) p v)
    (after : w ≤ p) :
    ¬Cradle.Glass.Exposure (a:=Ribbon.receiver305 g) j o (pitch j o m) p v := by
  have range : p ∈ Set.Icc w t := ⟨after,read.before.le.trans date.2⟩
  rintro (loss|rival|second)
  · obtain ⟨dye,paint⟩ := ed.stretch.dyed
    obtain ⟨u,σ,wp,path⟩ := retreatAll ed.stretch paint ed.left ⟨date.1.le,date.2⟩ loss.2
    exact stopAll ed.stretch paint ed.left (by have := ed.right;omega) ed.row wp date.2 path
  · exact rival.2.1 (longForeign ed range rival.1).1
  exact longGerm ed p range second.1 second.2.2.1 second.2.2.2.1
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

