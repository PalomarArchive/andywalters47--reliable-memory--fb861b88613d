module

public import Gacs.Paper.Frontier.DuetOrderedArm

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

/-- The site that really survives to become a member determines the
orientation. Propagate that orientation through the paid poll row. -/
theorem armOrder : ArmOrder := by
  intro g j o x a w t b u d D dry owner floor warm date quote voted fee growth home old
  obtain ⟨i,inside,rfl⟩ := Cradle.Splice.writer home
  have funds := Sprout.funds j
  have wu : w ≤ u := by
    apply le_of_add_le_add_right
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (500:Time) ≤ 1033) zero_le) zero_le) _).trans
      (date.le.trans fee.ge)
  have ut := (le_self_add.trans fee.le).trans owner.2.1
  have span : u ≤ a+reachSpan j.s := by
    refine (le_self_add.trans fee.le).trans (quote.le.trans ?_)
    unfold reachSpan
    gcongr
    norm_num
  have survey : Survey j o a u := fun l ok => ⟨dry u ut l ok,floor,span⟩
  have short : Survey j o a w := fun l ok => ⟨dry w (wu.trans ut) l ok,floor,wu.trans span⟩
  have start : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  obtain ⟨col,seen⟩ := survey.site (l:=i) ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr inside⟩
  have tight : 768*j.s.Q ≤ lossJ j.s := by unfold lossJ budgetJ;rw [show attribUnits=846302829 by decide];omega
  have ok := col.old_unbroken (j.table funds) j.orders span old tight
  have through (r) (k : r ∈ Set.Icc w u) :=
    col.old_live ok (start.trans_le k.1) k.2 (j.table funds) old.live
  obtain ⟨held⟩ := col.lifetime (z':=⟨pitch j o i,u⟩) wu through start le_rfl
    (seen w ⟨le_self_add.trans start.le,wu⟩) span
  exact orderedArm short warm voted inside ((faceStable j held old.former).1.trans growth)

#print axioms armOrder

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

