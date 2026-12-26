module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactLag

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

/-- The last unstruck column cannot jump 1300Q dwell units
in age. Roll it into the still clean era before the strike. -/
theorem Safe.back (zone : Safe (g:=g) j o t i)
    (near : Stage.around i 43 m) (stop : v ≤ t)
    (warm : 4*j.s.high < p) (paid : p+1300*(j.s.Q:Time)*j.s.high = v)
    (live : (atCell j.A ⟨pitch j o m,v⟩).kind.live)
    (no : (atCell j.A ⟨pitch j o m,v⟩).kind ≠ .member)
    (age : (atCell j.A ⟨pitch j o m,v⟩).age.val = j.s.U-1)
    (base : Twelve.colony (pitch j o m) (atCell j.A ⟨pitch j o m,v⟩).toHead = o) :
    Twelve.colony (pitch j o m) (atCell j.A ⟨pitch j o m,p⟩).toHead = o ∧
    Mature (atCell j.A ⟨pitch j o m,p⟩) (768*j.s.Q) := by
  let x := pitch j o m
  let a := p-2*j.s.high
  have pos := positive j
  have pad : a+2*j.s.high=p := tsub_add_cancel_of_le (by
    rify at warm pos ⊢;linarith only [warm,pos])
  have wide := width j
  have floor : 2*j.s.high ≤ a := by
    rify at warm pad ⊢;linarith only [warm,pad]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc] at paid ⊢
    rify at wide pad paid pos ⊢;linarith only [paid,pad,wide,pos]
  have past : a+j.s.high < p := by
    rify at pos pad ⊢;linarith only [pos,pad]
  have pv := le_self_add.trans paid.le
  obtain ⟨c,reads⟩ := zone.band (n:=m) (by unfold Stage.around at near ⊢;omega) floor stop
  have law := j.table (Sprout.funds j)
  have state : Mature (atCell j.A ⟨x,v⟩) 0 := ⟨live,no,age.ge⟩
  have stays := c.old_unbroken law j.orders span state (Nat.zero_le _)
  have idx := c.preserved law stays past pv le_rfl
    (show presentResidue j.A x v (index (atCell j.A ⟨x,v⟩).toHead) from ⟨live,rfl⟩)
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,v⟩) pv
    (fun w k => c.old_live stays (past.trans_le k.1) k.2 law live)
    past le_rfl (reads _ ⟨le_self_add.trans past.le,pv⟩) span
  have prev := h.older_role law state
  have count := priceSpan h 1300 (by simpa only [Nat.cast_ofNat] using paid.ge)
  have pay := (Cradle.Splice.meter j (Sprout.funds j) h no).2.1
  refine ⟨?_,prev.live,prev.former,?_⟩
  · unfold Twelve.colony
    rw [idx.2]
    exact base
  change 132*(atCell j.A ⟨x,v⟩).age.val ≤
    132*(atCell j.A ⟨x,p⟩).age.val + h.n + 132 at pay
  change (atCell j.A ⟨x,v⟩).age.val = j.s.U-1 at age
  change j.s.U-1 ≤ (atCell j.A ⟨x,p⟩).age.val + 768*j.s.Q
  change 2*h.n ≤ 3*(1300+1)*j.s.Q at count
  have := stockWidth j
  omega
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

