module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainLong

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

namespace Chain

namespace PaidBand
variable (W : PaidBand (g:=g) j o a t)
include W

/-- The two outside bands point inward. A solid panel joins
these inward observations on every consecutive pair. -/
theorem tile (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) (on : i+1 < j.s.Q) :
    belonging j.A o (pitch j o i) v ∧ belonging j.A o (pitch j o (i+1)) v ∧
      j.contact (pitch j o i) true v := by
  have east' : near j.A (pitch j o i) true = pitch j o (i+1) := forward_site _ _ _
  have west' : near j.A (pitch j o (i+1)) false = pitch j o i := by
    rw [←east'];exact opposite_pitch j _ true
  by_cases left : (i:ℤ)+64 ≤ Twelve.center j.s
  · obtain ⟨m,p,h⟩ := W.side date (aimPitch (D:=true) (o:=o) (i:=i) (by omega) left)
    rw [east'] at p
    exact ⟨m,p,h⟩
  by_cases right : Twelve.center j.s+64 ≤ (i:ℤ)+1
  · obtain ⟨m,p,h⟩ := W.side date (aimPitch (D:=false) (o:=o) on (by simpa using right))
    rw [west'] at p
    refine ⟨p,m,opposite_contact.mp ?_⟩
    rw [east']
    exact h
  have := reach_modulus j.s
  let m := i-((Twelve.center j.s).toNat-64)
  have ok : m < 128 := by unfold m;unfold Twelve.center at *;omega
  have eq : slot j.s m = i := by unfold slot m;unfold Twelve.center at *;omega
  have succ : slot j.s (m+1) = i+1 := by unfold slot at eq ⊢;omega
  have bond := core m ok
  have sides := pair bond
  have meet := firm.contact bond (W.panel.lane m ok.le) (by rw [east];exact W.panel.lane _ ok) date.2
  unfold onRow siteAt at sides
  unfold siteAt at meet
  rw [eq,succ] at sides
  rw [eq] at meet
  exact ⟨sides.1,sides.2,meet⟩

theorem whole (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) : addressed j.A o v := by
  have placed k (on : k < j.s.Q) :
      (Seventeen.row j.A o v k).kind = .member ∧ (Seventeen.row j.A o v k).addr.val = (k:ℤ) := by
    have m : belonging j.A o (pitch j o k) v := by
      cases k with
      | zero => exact (W.tile date core (i:=0) (by have := reach_modulus j.s;omega)).1
      | succ k => exact (W.tile date core on).2.1
    have here : pitch j o k = o+(k:ℤ)*j.s.B := rfl
    refine ⟨m.2,?_⟩
    change (atCell j.A ⟨pitch j o k,v⟩).addr.val = _
    simpa using matchPitch (c:=atCell j.A ⟨pitch j o k,v⟩) here m.1 0 (by simp)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro k on
    simp [(placed _ on).1,Kind.live]
  · intro k on
    have held := (W.tile date core on).2.2
    change j.contact (Seventeen.baseAt j.A o k) true v at held
    unfold Stage.contact at held
    rw [forward_site] at held
    exact held
  intro k on
  rw [Twelve.index,(placed k on).2,Int.emod_eq_of_lt (by omega) (by omega)]

end PaidBand

namespace Extended
variable (W : Extended (g:=g) j o a t)
include W

theorem tile (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) (on : i+1 < j.s.Q) :
    belonging j.A o (pitch j o i) v ∧ belonging j.A o (pitch j o (i+1)) v ∧
      j.contact (pitch j o i) true v :=
  W.paidBand.tile date core on

theorem whole (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) : addressed j.A o v :=
  W.paidBand.whole date core

end Extended


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

