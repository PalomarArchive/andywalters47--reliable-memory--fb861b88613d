module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineToll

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

/-- Every tested pitch on a sector is an actual physical address. -/
theorem locatedSite (area : sector j.s o y D) (cnt : i ≤ 120) :
    ∃ k < j.s.Q, site j y D i = pitch j o k := by
  obtain ⟨k,rfl,pos,where₀⟩ := area
  have h : innerAddr j.s (k+i*sign D) := by
    unfold innerAddr at pos ⊢
    cases D <;> simp [sign,Twelve.center] at where₀ ⊢ <;> omega
  refine ⟨(k+i*sign D).toNat,by unfold innerAddr at h;omega,?_⟩
  simp only [site,Locus.ray,pitch,Nineteen.place,Int.toNat_of_nonneg h.1]
  ring

theorem edgeInside (s : Level) (l : m < s.Q) (D : Bool) : edge s D m < s.Q := by
  cases D <;> simp [edge] <;> omega

theorem sectorIndex (l : m < j.s.Q) :
    sector j.s o (pitch j o (edge j.s D m)) D ↔
      if D then (m:ℤ)+200 ≤ Twelve.center j.s else
        Twelve.center j.s+200 ≤ (j.s.Q:ℤ)-1-m := by
  have h := edgeInside j.s l D
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  constructor
  · rintro ⟨k,same,_,side⟩
    have eq : (edge j.s D m:ℤ) = k := mul_right_cancel₀ pos.ne' (add_left_cancel same)
    subst k
    cases D <;> simp [edge] at side ⊢ <;> omega
  intro side
  refine ⟨edge j.s D m,rfl,by unfold innerAddr;omega,?_⟩
  cases D <;> simp [edge] at side ⊢ <;> omega

theorem nextEdge (l : m+1 < j.s.Q) (D : Bool) :
    site j (pitch j o (edge j.s D m)) D 1 = pitch j o (edge j.s D (m+1)) := by
  cases D <;> simp [site,Locus.ray,pitch,Nineteen.place,edge,sign,
    Nat.cast_sub (by omega : m+1 ≤ j.s.Q-1),Nat.cast_sub (by omega : m ≤ j.s.Q-1),
    Nat.cast_sub (by omega : 1 ≤ j.s.Q)] <;> ring

namespace Window
variable (W : Window (g:=g) j o a t)
include W

theorem zone (area : sector j.s o y D) (au : a ≤ u) (uv : u ≤ v)
    (room : v ≤ a+14000000000*j.s.high) (span : v ≤ u+11000000000*j.s.high) :
    Zone (g:=g) j o y D u v := by
  obtain ⟨k,ok,place⟩ := locatedSite (i:=0) area (by decide)
  change (Locus.ray j.s y D).place 0 = _ at place
  rw [ray_zero] at place
  have stop := room.trans W.room
  constructor
  · rw [place] at area ⊢
    exact surveyOfCoverage W.dry W.floor W.spent ok area au uv stop span
  · intro i hi
    obtain ⟨m,good,atM⟩ := locatedSite area hi
    rw [atM]
    exact W.tested au uv stop _ good
  exact fun _ _ z h => W.young z ⟨au.trans h.1,h.2.trans room⟩ _

end Window

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

