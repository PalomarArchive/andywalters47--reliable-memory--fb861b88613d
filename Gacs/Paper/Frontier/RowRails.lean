module

public import Gacs.Paper.Frontier.RowBase
public import Gacs.Paper.Uniform.LiveScalarCompute

/-! CLAUDE_1, 23 December 2026. §19.3. The voted side flags occupy rails 44–53. After the idle quarter of the
first round no job of Compute writes them: legalization, argument loads, the result and the random word all
write elsewhere. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

namespace Cycle.Legal
open Stage.Pending Loading Live.Parity.Height Live.Recover Systematic
open Live.Parity.Pulse.BusRun (clearAt)
variable {v : Live.Visit} {k r : ℕ} {q : Live.Task}

def OnRow (k : ℕ) := 44 ≤ k ∧ k < 54

structure Spared (k : ℕ) (q : Live.Task) : Prop where
  leg : q.leg = none
  same : ∀ o, clearAt o k → clearAt (q.assign o) k
  spare : Scalar.spare q k
  clean : ∀ u, q.pending = some u → u.scope.number ≠ 7

theorem Spared.none : Spared k blank :=
  ⟨rfl,fun _ h => h,Scalar.quietZero _ rfl,fun _ h => by cases h⟩

theorem Spared.sets (mark : OnRow k) (slot : Spared k q) : sets q k .keep := by
  refine ⟨slot.leg,?_⟩
  intro o free
  have off : Systematic.quiet ((q.pending.map
      (fun u => scalarJob u ((q.pending.map Receiver.program).getD {}).narrow)).getD {}) k := by
    cases e : q.pending with
    | none => exact ⟨rfl,rfl⟩
    | some u =>
      exact (Receiver.protectedAt (slot.clean u e) (Or.inl (mark.2.trans (by decide)))
        (lt_of_lt_of_le (by decide) mark.1) (slot.spare _ e)).2
  unfold moves narrowRow
  obtain ⟨a,b,c⟩ := (slot.same o free).mirror.row off.1
  exact ⟨a,b,c.trans off.2⟩

theorem rowAway {a : ℕ} (mark : OnRow k) (place : a < 22 ∨ a = drawSlot) : Warp.away k a := by
  unfold Warp.away Live.low Live.high Slot.box
  simp only [Bool.toNat_false,Bool.toNat_true]
  have skip : k ≠ Systematic.relay := by unfold OnRow at mark;unfold Systematic.relay Slot.work;omega
  unfold OnRow at mark
  rcases place with q|rfl
  · omega
  change _ ∧ _ ∧ k ≠ 2*55 + 0 ∧ k ≠ 2*55+1
  omega

variable (mark : OnRow k) (inside : Wave.inside v.s v.addr) (scale : Height.Scale v.s.plan r)
include mark

theorem rowTally {a : ℕ} (small : a < 22) (x : ℕ) : Spared k (tally a x) := by
  have low : k ≠ Slot.box a false := by unfold OnRow at mark; simp [Slot.box];omega
  have high : k ≠ Slot.box a true := by unfold OnRow at mark; simp [Slot.box];omega
  refine ⟨rfl,?_,Scalar.quietZero _ rfl,fun _ h => by cases h⟩
  intro o h
  refine ⟨h.1,h.2.1,?_⟩
  change (if k = Slot.box a true then _ else if k = Slot.box a false then _ else o.action k) = Act.keep
  rw [ite_eq_right high,ite_eq_right low]
  exact h.2.2

include inside scale
theorem rowLegal {a : ℕ} (small : a < 22) (t : ℕ) : Spared k (v.legalize a t) := by
  have far (b : ℕ) (h : b < 22) : k ≠ 2*b := by unfold OnRow at mark;omega
  unfold Visit.legalize
  dsimp only
  split
  · exact rowTally mark small _
  split
  · exact .none
  split
  · exact ⟨rfl,fun _ h => h,Scalar.decoder _ _ _ _ (far _ (by decide)),fun _ h => by
      cases h;exact (by decide : (0:ℕ) ≠ 7)⟩
  next early _ _ =>
    have bound : Slot.check (t/(v.gap+2*v.code)) < 22 := by unfold Slot.check;omega
    exact ⟨rfl,fun _ h => h,Scalar.encoder _ _ _ _ _ inside scale (.inl rfl)
      (Or.inl (bound.trans (by decide))) (rowAway mark (.inl bound)),fun _ h => by
        cases h;exact (by decide : (0:ℕ) ≠ 7)⟩

theorem rowPrep (a t : ℕ) : Spared k (v.prepare a t) := by
  have far (b : ℕ) (h : b < 22) : k ≠ 2*b := by unfold OnRow at mark;omega
  unfold Visit.prepare
  dsimp only
  split
  · apply rowLegal mark inside scale
    split;decide
    unfold Slot.retrieved
    exact lt_of_le_of_lt (Nat.add_le_add_left (Bool.toNat_le _) _) (by decide)
  generalize t - (if a == 0 then 6*v.legalPeriod else 0) = u
  have com {on : Bool} {x y z : ℕ} (h : y < 22) (d : on = true) : Spared k (v.comp on x y z) := by
    subst d
    exact ⟨rfl,fun _ h => h,Scalar.decoder _ _ _ _ (far _ h),fun _ h => by
      cases h;exact (by decide : (0:ℕ) ≠ 7)⟩
  split
  · exact com (by unfold Slot.arg;decide) rfl
  split
  · exact .none
  split
  · exact com (by unfold Slot.arg;split <;> decide) rfl
  have h (b : Bool) : k ≠ Systematic.pin (.adjArgument b) := by
    unfold OnRow at mark
    cases b <;> simp [Systematic.pin,Track.number] <;> omega
  have f (b : Bool) : (Live.Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  refine ⟨rfl,fun _ h => h,Scalar.directPin _ (.adjacent _) _ _ _ (h _) (f _),fun _ h => ?_⟩
  cases h
  have n (b : Bool) : (Live.Scope.adjacent b).number ≠ 7 := by cases b <;> decide
  exact n _

/-- Every job of Compute outside the idle quarter of the first round leaves the voted rails alone. -/
theorem rowCompute (c : Live.Clock) (past : c.round = 0 → c.unit ≤ c.tick) :
    Spared k (v.compute c) := by
  unfold Visit.compute
  split
  · exact .none
  rename_i active
  have small : c.round < 3 := by
    by_contra! bad;exact active (by simp [bad])
  split
  · rw [ite_eq_right (by omega)]
    exact .none
  split
  · exact rowPrep mark inside scale _ _
  split
  · have eq : Slot.vote c.round < 22 := by unfold Slot.vote;omega
    exact ⟨rfl,fun _ h => h,Scalar.encoder _ _ _ _ _ inside scale
      (.inr (.inl rfl)) (.inl (eq.trans (by decide))) (rowAway mark (.inl eq)),fun _ h => by
        cases h;exact (by decide : (5:ℕ) ≠ 7)⟩
  split
  · exact ⟨rfl,fun _ h => h,Scalar.encoder _ _ _ _ _ inside scale
      (.inr (.inr rfl)) (.inr rfl) (rowAway mark (.inr rfl)),fun _ h => by
        cases h;exact (by decide : (6:ℕ) ≠ 7)⟩
  exact .none

omit inside scale
theorem rowAfter {s : Level} {i d : ℕ} (on : i < s.Q) (scale : Height.Scale s.plan r) (late : enter s ≤ d) :
    sets ((localVisit s i).compute (Live.clock s d)) k .keep := by
  apply (rowCompute (v:=localVisit s i) mark ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr on⟩ scale _ _).sets mark
  intro z
  change (d-s.compute)/(s.compute/3) = 0 at z
  change s.compute/3/4 ≤ (d-s.compute)%(s.compute/3)
  have eq := Nat.mod_add_div (d-s.compute) (s.compute/3)
  rw [z,Nat.mul_zero,Nat.add_zero] at eq
  rw [eq]
  unfold enter Eval.unit Eval.span at late
  omega

end Cycle.Legal
end
end Gacs.Paper.Frontier.WorkBand
