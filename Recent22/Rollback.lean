module

public import Recent22.Route

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

/-- The same holding argument covers one or six hundred colony widths.
The finite age deficit is retained from the lateral transfer. -/
theorem rollbackStock (j : MachineStage g) (r : Time)
    (col : Seventeen.Locus.Column j.A x u r) (views : ∀ v ∈ Set.Icc u r, viewed j.A x v)
    (pad : u+2*j.s.high = p) (pr : p ≤ r) (budget : r ≤ p+600*halfRead j.s)
    (base : Twelve.colony x (atCell j.A ⟨x,r⟩).toHead = o)
    (state : Mature (atCell j.A ⟨x,r⟩) 72180) :
    Twelve.colony x (atCell j.A ⟨x,p⟩).toHead = o ∧
    Mature (atCell j.A ⟨x,p⟩) (768*j.s.Q) := by
  have pos := Damage.positive j.s
  have wide := Glass.Barrier.huge j
  have span : r ≤ u+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at wide pos pad budget ⊢;linarith only [wide,pos,pad,budget]
  have past : u+j.s.high < p := by
    rify at pos pad ⊢;linarith only [pos,pad]
  have law := j.table (Sprout.funds j)
  have room : 72180 ≤ lossJ j.s := by
    have size := stockWidth j
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have stays := col.old_unbroken law j.orders span state room
  have idx := col.preserved law stays past pr le_rfl
    (show presentResidue j.A x r (index (atCell j.A ⟨x,r⟩).toHead) from ⟨state.live,rfl⟩)
  obtain ⟨h⟩ := col.lifetime (z':=⟨x,r⟩) pr
    (fun w k => col.old_live stays (past.trans_le k.1) k.2 law state.live)
    past le_rfl (views _ ⟨le_self_add.trans past.le,pr⟩) span
  have prev := h.older_role law state
  have count := priceSpan h 600 (by rw [Nat.cast_ofNat,mul_assoc];exact budget)
  have cost := (Cradle.Splice.meter j (Sprout.funds j) h state.former).2.1
  refine ⟨?_,prev.live,prev.former,?_⟩
  · unfold Twelve.colony
    rw [idx.2]
    exact base
  change 132*(atCell j.A ⟨x,r⟩).age.val ≤
    132*(atCell j.A ⟨x,p⟩).age.val + h.n + 132 at cost
  have age : j.s.U-1 ≤ (atCell j.A ⟨x,r⟩).age.val+72180 := state.age
  change j.s.U-1 ≤ (atCell j.A ⟨x,p⟩).age.val + 768*j.s.Q
  change 2*h.n ≤ 3*(600+1)*j.s.Q at count
  have := stockWidth j
  omega


end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
