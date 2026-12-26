module

public import Gacs.Paper.Frontier.DuetRidgePrefix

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

theorem sectorHome (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 500) (range : q ∈ Set.Icc w t)
    (outer : sector j.s O x D) (yes : belonging j.A O x q) : O = o := by
  by_contra miss
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  rcases le_total q (w+4000000000*j.s.high) with short|long
  · exact miss (prefixHome r near range short yes)
  have slices : Slices j.A O x D w q := Slices.prefix (rivalSlices r near miss outer) range.2
  obtain ⟨z,after,short,act⟩ := Slices.earlier slices (j.slice_bound funds) yes le_rfl long
  exact miss (prefixHome r near ⟨after.le,short.trans (long.trans range.2)⟩ short act)

theorem central (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 500) (range : q ∈ Set.Icc w t)
    (miss : O ≠ o) (yes : belonging j.A O x q) :
    |addrAt j.A ⟨x,q⟩ - center j.s| < 200 := by
  have legal : Twelve.legal (atCell j.A ⟨x,q⟩).toHead := (j.data x q).core.property
  have inside : innerAddr j.s (addrAt j.A ⟨x,q⟩) := by
    simpa [Twelve.legal,yes.2,addrAt] using legal
  have base : x = O+addrAt j.A ⟨x,q⟩*j.s.B := sub_eq_iff_eq_add.mp yes.1
  rw [abs_lt]
  constructor
  · by_contra! low
    exact miss (sectorHome (D:=true) r near range ⟨_,base,inside,by simp;omega⟩ yes)
  by_contra! high
  exact miss (sectorHome (D:=false) r near range ⟨_,base,inside,by simp;omega⟩ yes)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

