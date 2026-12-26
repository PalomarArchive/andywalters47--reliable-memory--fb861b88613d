module

public import Gacs.Paper.Frontier.DuetImpactPrinted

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

/-- The last-stock cutoff applies everywhere in the local
aisle of a protected digit, independent of the state at the hit. -/
theorem Peak.missing (peak : Peak (g:=g) j o t q i n)
    (safe : Safe (g:=g) j o t m)
    (near : Near j.s (pitch j o m) x 700) (after : q+1 ≤ v) (done : v ≤ t)
    (base : Twelve.colony x (atCell j.A ⟨x,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨x,v⟩) (15000000*j.s.Q) := by
  obtain ⟨d,small,rfl⟩ := near
  have mid := safe.interior
  unfold Stage.inside at mid
  rw [abs_le] at small
  let l := ((m:ℤ)+d).toNat
  have cast : (l:ℤ) = (m:ℤ)+d := by unfold l;omega
  have eq : pitch j o m + d*j.s.B = pitch j o l := by
    unfold pitch Nineteen.place
    rw [cast];ring
  rw [eq] at base ⊢
  exact fun old => peak.last m safe l (by unfold Stage.around;omega)
    v ⟨after,done⟩ ⟨base,old⟩

theorem protectedSide (clear : FirstShield (g:=g) j o t scar)
    (f : Scalar.Symbols j.s) (away : Twenty.outside scar f.val)
    (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    Safe (g:=g) j o t (Caller.offset j.s f k) := by
  obtain ⟨mid,dry⟩ := clear.2 f away k
  have right := (reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid).2
  have buffer : 5000 ≤ Curtain.radius := by decide
  exact ⟨by unfold Stage.inside at *;omega,by omega,
    fun h within => dry h (by unfold Stage.around at *;omega)⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

