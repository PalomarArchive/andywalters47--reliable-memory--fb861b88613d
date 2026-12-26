module

public import Gacs.Paper.Frontier.CurtainBallotGoal

/-! §19.7. A completed scalar vote survives subsequent Compute jobs, including the legalizer, address pins and the random encoder. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar.Both
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable (b : Bool)
def dest (l : Fin 3) := Slot.box (Slot.vote l.val) b

variable (w : Visit) (l : Fin 3)
    (addr : Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)

theorem outside {a : ℕ} (h : 8 ≤ a) : dest b l ≠ 2*a := by unfold dest Slot.box Slot.vote; cases b <;> simp <;> omega

theorem digit (l : Fin 3) : 10 ≤ dest b l ∧ dest b l ≤ 15 := by unfold dest Slot.box Slot.vote; cases b <;> simp <;> omega

theorem voteOff {a : ℕ} (off : a ≠ Slot.vote l.val) : Warp.away (dest b l) a := by
  have e := digit b l
  unfold Warp.away Live.low Live.high Slot.box
  simp only [Bool.toNat_false,Bool.toNat_true]
  unfold dest Slot.box at *
  unfold Systematic.relay Slot.work
  cases b <;> simp at * <;> omega

include addr ok in
theorem safeLegal (a t : ℕ) : spare (w.legalize a t) (dest b l) := by
  unfold Visit.legalize
  dsimp only
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (outside b l (by decide))
  apply encoder _ _ _ _ _ addr ok (.inl rfl)
  · left;unfold Slot.check;omega
  apply voteOff b
  have e (u : ℕ) : Slot.check u ≠ Slot.vote l.val := by unfold Slot.check Slot.vote;omega
  exact e _

include addr ok in
theorem safePrepare (a t : ℕ) : spare (w.prepare a t) (dest b l) := by
  unfold Visit.prepare
  dsimp only
  split
  · apply safeLegal b w l addr ok
  generalize t - (if a == 0 then 6*w.legalPeriod else 0) = u
  split
  · exact decoder _ _ _ _ (outside b l (Nat.le_add_right 8 _))
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (outside b l (Nat.le_add_right 8 _))
  have e (zz : Bool) : dest b l ≠ Systematic.pin (.adjArgument zz) := by
    have d := digit b l
    cases zz <;> simp [Systematic.pin,Track.number] <;> omega
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  exact directPin _ (.adjacent _) _ _ _ (e _) (f _)

theorem safeFlags (t : ℕ) : spare (w.flags t) (dest b l) := by
  unfold Visit.flags
  dsimp only
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  have o (n : ℕ) (h : 8 ≤ n) : dest b l ≠ Systematic.pin (whole n) := outside b l h
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split
  · exact directPin _ (.adjacent _) _ _ _ (o (Slot.flag _) (by unfold Slot.flag;omega)) (f _)
  exact directPin _ (.adjacent _) _ _ _ (o (Slot.flagCheck _) (by unfold Slot.flagCheck;omega)) (f _)

include addr ok in
theorem safeCompute (n : ℕ) (lo : moment w.s l + w.code ≤ n) :
    spare (w.compute (clock w.s n)) (dest b l) := by
  let c := clock w.s n
  change spare (w.compute c) _
  unfold Visit.compute
  split
  · exact quietZero _ rfl
  rename_i active
  have small : c.round < 3 := by
    by_contra! bad;exact active (by simp [bad])
  split
  · split
    · exact safeFlags b w l _
    exact quietZero _ rfl
  split
  · exact safePrepare b w l addr ok _ _
  split
  · rename_i inTime
    apply encoder _ _ _ _ _ addr ok (.inr (.inl rfl)) (Or.inl (by unfold Slot.vote;omega))
    apply voteOff b
    intro eq
    have same : c.round = l.val := Nat.add_left_cancel eq
    have e : n-w.s.compute = c.tick + c.round*Eval.span w.s :=
      (Nat.mod_add_div' _ _).symm
    rw [same] at e
    have u : c.unit = Eval.unit w.s := rfl
    unfold moment Wave.due Wave.origin at lo
    omega
  split
  · exact encoder _ _ .random _ _ addr ok (.inr (.inr rfl)) (.inr rfl)
      (voteOff b l (by unfold Slot.work Slot.vote;omega))
  exact quietZero _ rfl


end
end Gacs.Paper.Uniform.Live.Parity.Scalar.Both


