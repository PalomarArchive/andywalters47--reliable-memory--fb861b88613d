module

public import Spent21.Source
public import Gacs.Paper.Frontier.DuetDateStock

/-! Only the survey ending at the questioned stock date is needed.
The latest such integer, or the first return itself, starts the clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


namespace FreshSource
variable (src : FreshSource j o p x b t) (row : cohort j.r j.h o t)
include src row

theorem swept (floor : 4*j.s.high < b)
    (date : b+oldLag j.s j.s.Q ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q) := by
  have owner := src.owner
  have pv : p ≤ v := (le_self_add.trans src.paid).trans (le_self_add.trans date)
  rcases le_total (b+1200*(j.s.Q:Time)*j.s.high) v with late|early
  · exact src.noRelapse (Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega))
      X v late done base
  intro old
  have fee : 2*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans floor.le
  obtain ⟨a,eq⟩ := exists_add_of_le fee
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have warm : 2*j.s.high ≤ a := by rify at floor eq ⊢;linarith only [floor,eq]
  have paid : a+j.s.high < b := by rify at eq pos ⊢;linarith only [eq,pos]
  have span : v ≤ a+reachSpan j.s := by
    have bound : j.s.high ≤ (j.s.Q:Time)*j.s.high := le_mul_of_one_le_left zero_le
      (by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
    unfold reachSpan
    rw [mul_assoc] at early ⊢
    rify at bound early eq pos ⊢
    linarith only [bound,early,eq,pos]
  have survey : Survey j o a v := fun k on => ⟨src.clear v done (pv.trans le_self_add) k on,warm,span⟩
  have sheet := oldSurvey j (Sprout.funds j) survey base old le_rfl paid date
  obtain ⟨k,ok,loc⟩ := Cradle.Splice.spot owner.1.1
  subst x
  exact (((sheet k ok).1 b paid le_rfl).1.former owner.1.1.2)

theorem lastStock (floor : 4*j.s.high < b) :
    ∃ q n, LastStock (g:=g) j o b t q n := by
  let P (k : ℕ) := b ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : b ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ t → P k → (k:Time) ≤ q) : Spent (g:=g) j o (q+1) t := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ t ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊t⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ t :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,site,start,?_,Or.inr ?_,last _ start ?_⟩
    · exact le_of_not_ge (fun late => src.swept row floor late ht home old)
    · change y = pitch j o n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  exact ⟨b,0,by have := (stages j.s).1; omega,le_rfl,le_self_add,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩

end FreshSource

end
end Gacs.Paper.Frontier.Cradle.Glass
