module

public import Survey23.Sides
public import Survey23.Trail
public import Survey23.Paid

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Home
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Spine Spine.Passage
variable {T : Time}

/-- The history from a later member to the level trial can cross
unpaid exits. Only the 40-trillion-dwell trial itself uses paid exits. -/
theorem middle (area : Coverage (g:=g) j o r T) (floor : 4*j.s.high ≤ r)
    (spent : Spent (g:=g) j o r T) (first : r ≤ a) (stop : t ≤ T)
    (room : a+40000000000000*j.s.high ≤ t) (width : t ≤ a+135000000000000*j.s.high)
    (paid : PaidAt j o a (a+40000000000000*j.s.high))
    (here : OneCore.mid (g:=g) j o x) (hit : belonging j.A o x t) :
    ∃ u, a ≤ u ∧ u ≤ t ∧
      ∀ D, ∃ k < j.s.Q, sector j.s o (pitch j o k) D ∧ belonging j.A o (pitch j o k) u := by
  let b := a+40000000000000*j.s.high
  have bt : b ≤ t := room
  have span : t ≤ a+reachSpan j.s := by
    refine width.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j; omega : 135000000000000 ≤ 10000000*j.s.Q)
  have P : Chain.Interior.Panel (g:=g) j o a b := by
    constructor
    intro i cap
    have site := Chain.Interior.slot_at j cap
    have path := OneCore.trail area floor spent site first (show a ≤ b from le_self_add)
      (bt.trans stop) (bt.trans span)
    exact path.lane (fun z hz => paid z hz _)
  obtain ⟨u,v,start,space,limit,level⟩ := Chain.Interior.plateau P le_rfl
  have history : ∀ y, OneCore.mid (g:=g) j o y → OneCore.Trail (g:=g) j o y a t := by
    intro y mid
    obtain ⟨i,_,hi,rfl⟩ := Chain.Interior.index_of_mid mid
    exact OneCore.trail area floor spent (Chain.Interior.slot_at j (i:=i) (by omega))
      first (le_self_add.trans room) stop span
  have beg : beginRim j.s a ≤ v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6600000000)
      zero_le) _).trans (start.trans (le_self_add.trans space))
  obtain ⟨y,mid,live⟩ := OneCore.return_mid history beg (limit.trans bt) le_rfl here hit
  exact ⟨u,le_self_add.trans start,le_self_add.trans (space.trans (limit.trans bt)),
    Chain.Interior.tips P start level space mid live⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Home
