module

public import Gacs.Paper.Frontier.DuetLocalSpan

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

theorem Edition.rivals (r : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 405) (miss : O ≠ o) (outer : sector j.s O x D) :
    Slices j.A O x D w t := by
  intro u v early order done span
  have bound (i : ℕ) (small : i ≤ 120) :=
    extend (j:=j) (n:=530) near (inward (j:=j) (x:=x) (D:=D) small) (by decide)
  have past : a ≤ u := (le_self_add.trans r.stretch.start.le).trans early
  refine ⟨outer,order,span,?_,?_,?_⟩
  · intro k small
    exact sectionOf (j:=j) (r.stretch.sc _ (by obtain ⟨d,l,h⟩ := bound k small; exact ⟨d,by omega,h⟩)).1 past done
  · intro k small τ date
    exact (r.stretch.sc _ (by obtain ⟨d,l,h⟩ := bound k small; exact ⟨d,by omega,h⟩)).2.1 τ ⟨past.trans date.1,date.2.trans done⟩
  intro k small τ date y base stock
  apply miss
  exact base.symm.trans (r.old (bound k small)
    ⟨(early.trans le_self_add).trans date.1,date.2.trans done⟩ stock)

theorem Edition.paidPrefix (r : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 405) (range : q ∈ Set.Icc w t)
    (short : q ≤ w+4000000000*j.s.high) (yes : belonging j.A O x q) : O = o := by
  have wide : 44100*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast reach_modulus j.s) zero_le
  have fee : q ≤ a+reachSpan j.s := by
    have early := r.low
    unfold reachSpan
    rw [mul_assoc] at early ⊢
    rify at early wide short ⊢
    linarith only [early,short,wide,NNReal.coe_nonneg j.s.high]
  apply prefixHome (r.shorter range.1 range.2 fee) _ ⟨range.1,le_rfl⟩ short yes
  obtain ⟨d,l,h⟩ := near; exact ⟨d,by omega,h⟩

theorem Edition.sectorHome (r : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 405) (range : q ∈ Set.Icc w t)
    (outer : sector j.s O x D) (yes : belonging j.A O x q) : O = o := by
  by_contra miss
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  rcases le_total q (w+4000000000*j.s.high) with short|long
  · exact miss (r.paidPrefix near range short yes)
  have slices : Slices j.A O x D w q := Slices.prefix (r.rivals near miss outer) range.2
  obtain ⟨z,after,short,act⟩ := Slices.earlier slices (j.slice_bound funds) yes le_rfl long
  exact miss (r.paidPrefix near ⟨after.le,short.trans (long.trans range.2)⟩ short act)

theorem Edition.central (r : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 405) (range : q ∈ Set.Icc w t)
    (miss : O ≠ o) (yes : belonging j.A O x q) :
    |addrAt j.A ⟨x,q⟩ - center j.s| < 200 := by
  have legal : Twelve.legal (atCell j.A ⟨x,q⟩).toHead := (j.data x q).core.property
  have inside : innerAddr j.s (addrAt j.A ⟨x,q⟩) := by
    simpa [Twelve.legal,yes.2,addrAt] using legal
  have base : x = O+addrAt j.A ⟨x,q⟩*j.s.B := sub_eq_iff_eq_add.mp yes.1
  rw [abs_lt]
  constructor
  · by_contra! low
    exact miss (Edition.sectorHome (D:=true) r near range ⟨_,base,inside,by simp;omega⟩ yes)
  by_contra! high
  exact miss (Edition.sectorHome (D:=false) r near range ⟨_,base,inside,by simp;omega⟩ yes)

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

