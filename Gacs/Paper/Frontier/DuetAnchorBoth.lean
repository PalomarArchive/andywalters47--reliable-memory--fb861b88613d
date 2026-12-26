module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetAnchorIn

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

namespace Passage
open Seventeen.Locus

theorem outer (W : Window (g:=g) j o a t) (aim : aimed j.s o x D 200)
    (lo : a+6600000000*j.s.high ≤ v) (hi : v ≤ a+9500000000*j.s.high) :
    belonging j.A o x v := by
  have sector' : sector j.s o x D := aim
  obtain ⟨k,eq,on,_⟩ := aim
  have pos : k.toNat < j.s.Q := by unfold innerAddr at on; omega
  have here : x = pitch j o (edge j.s D (edge j.s D k.toNat)) := by
    have inv : edge j.s D (edge j.s D k.toNat) = k.toNat := by
      cases D <;> simp [edge]; omega
    simp only [inv,pitch,Nineteen.place,Int.toNat_of_nonneg on.1]
    exact eq
  rw [here] at sector' ⊢
  exact bothWings W lo hi D _ sector' (edgeInside _ pos D)

/-- Each inward position costs only one marking interval of
right-end slack. There is no separate charge per physical read. -/
theorem takeSteps (W : Window (g:=g) j o a t) (k : ℕ) (fit : k ≤ 136)
    (aim : aimed j.s o x D (200-k)) (lo : a+6600000000*j.s.high ≤ v)
    (hi : v+((k:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high) :
    belonging j.A o x v := by
  induction k generalizing x v with
  | zero => exact outer W aim lo (le_self_add.trans hi)
  | succ k ih =>
    by_cases ready : aimed j.s o x D 200
    · exact outer W ready lo (le_self_add.trans hi)
    have way : aimed j.s o (near j.A x (!D)) D (200-k) := by
      rw [show 200-k = 200-(k+1)+1 by omega]
      exact aim.prev ready
    have room : v+3200500*j.s.high+((k:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high := by
      convert hi using 1
      push_cast
      ring
    have h := (inward W (way.less (by omega : 64 ≤ 200-k)) lo (le_self_add.trans room)
      (fun _ date => ih (by omega) way (lo.trans date.1)
        ((add_le_add_left date.2 _).trans room))).1
    have pos := opposite_pitch j x (!D)
    rw [Bool.not_not] at pos
    rwa [pos] at h

/-- All but 127 central positions are continuously occupied, and
each outside position agrees with its immediate inward neighbor. -/
theorem sixtyFour : SixtyFour := by
  intro g j o x a t v D W lo hi way
  have room : v+3200500*j.s.high+((136:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi
  have held (z : Time) (h : z ∈ Set.Icc v (v+3200500*j.s.high)) : belonging j.A o x z :=
    takeSteps W 136 le_rfl way (lo.trans h.1)
      (by push_cast; exact (add_le_add_left h.2 _).trans room)
  exact ⟨held _ ⟨le_rfl,le_self_add⟩,inward W way lo (le_self_add.trans room) held⟩

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

