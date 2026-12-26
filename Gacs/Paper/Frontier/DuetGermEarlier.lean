module

public import Gacs.Paper.Frontier.DuetGermDonor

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

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- Each suffix of the retained life has its starting address
and positive age. The last 266 dwells cost at most four ages. -/
theorem earlier (c : Seventeen.Locus.Column j.A x a t)
    (seen : ∀ q ∈ Set.Icc a t, viewed j.A x q)
    (early : a+j.s.high < w) (time : v ∈ Set.Icc w t)
    (span : t ≤ a+reachSpan j.s)
    (young : Growing (g:=g) j x v (n+1))
    (wb : w ≤ b) (live : ∀ q ∈ Set.Icc b v, (j.data x q).kind.live)
    (z : Time) (bz : z ∈ Set.Icc b v) :
    (j.data x z).kind = .germ ∧ addrAt j.A ⟨x,z⟩ = addrAt j.A ⟨x,v⟩ ∧
    0 < posAge j x z ∧ posAge j x z ≤ posAge j x v ∧
    (v ≤ z+266*j.s.high → posAge j x v ≤ posAge j x z + 4) := by
  have after := early.trans_le (wb.trans bz.1)
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,v⟩) bz.2 (fun _ r => live _ ⟨bz.1.trans r.1,r.2⟩)
    after time.2 (seen z ⟨le_self_add.trans after.le,bz.2.trans time.2⟩) span
  obtain ⟨germ,eq⟩ := raw h young.1
  have off : (j.data x v).kind ≠ .member := by rw [young.1];decide
  obtain ⟨up,price,short⟩ := Cradle.Splice.meter j (funds j) h off
  refine ⟨germ,eq,?_,up,short⟩
  change 132*posAge j x v ≤ 132*posAge j x z+h.n+132 at price
  have charge : h.n ≤ 15000000*j.s.Q := h.charges
  have age := young.2.1
  omega

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

