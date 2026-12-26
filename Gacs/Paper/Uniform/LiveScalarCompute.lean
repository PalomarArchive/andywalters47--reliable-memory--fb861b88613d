module

public import Gacs.Paper.Uniform.LiveScalarQuiet

/-! §19.7. A completed scalar vote survives subsequent Compute jobs, including the legalizer, address pins and the random encoder. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable (w : Visit) (l : Fin 3)
    (addr : Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)

theorem outside {a : ℕ} (h : 8 ≤ a) : dest l ≠ 2*a := by unfold dest Slot.vote;omega

theorem digit (l : Fin 3) : 10 ≤ dest l ∧ dest l ≤ 14 := by unfold dest Slot.vote;omega

theorem voteOff {a : ℕ} (off : a ≠ Slot.vote l.val) : Warp.away (dest l) a := by
  have e := digit l
  unfold Warp.away Live.low Live.high Slot.box
  simp only [Bool.toNat_false,Bool.toNat_true]
  unfold dest at *
  unfold Systematic.relay Slot.work
  omega

include addr ok in
theorem safeLegal (a t : ℕ) : spare (w.legalize a t) (dest l) := by
  unfold Visit.legalize
  dsimp only
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (outside l (by decide))
  apply encoder _ _ _ _ _ addr ok (.inl rfl)
  · left;unfold Slot.check;omega
  apply voteOff
  have e (u : ℕ) : Slot.check u ≠ Slot.vote l.val := by unfold Slot.check Slot.vote;omega
  exact e _

include addr ok in
theorem safePrepare (a t : ℕ) : spare (w.prepare a t) (dest l) := by
  unfold Visit.prepare
  dsimp only
  split
  · apply safeLegal w l addr ok
  generalize t - (if a == 0 then 6*w.legalPeriod else 0) = u
  split
  · exact decoder _ _ _ _ (outside l (Nat.le_add_right 8 _))
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (outside l (Nat.le_add_right 8 _))
  have e (b : Bool) : dest l ≠ Systematic.pin (.adjArgument b) := by
    have d := digit l
    cases b <;> simp [Systematic.pin,Track.number] <;> omega
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  exact directPin _ (.adjacent _) _ _ _ (e _) (f _)

theorem safeFlags (t : ℕ) : spare (w.flags t) (dest l) := by
  unfold Visit.flags
  dsimp only
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  have o (n : ℕ) (h : 8 ≤ n) : dest l ≠ Systematic.pin (whole n) := outside l h
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split
  · exact directPin _ (.adjacent _) _ _ _ (o (Slot.flag _) (by unfold Slot.flag;omega)) (f _)
  exact directPin _ (.adjacent _) _ _ _ (o (Slot.flagCheck _) (by unfold Slot.flagCheck;omega)) (f _)

include addr ok in
theorem safeCompute (n : ℕ) (lo : moment w.s l + w.code ≤ n) :
    spare (w.compute (clock w.s n)) (dest l) := by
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
    · exact safeFlags w l _
    exact quietZero _ rfl
  split
  · exact safePrepare w l addr ok _ _
  split
  · rename_i inTime
    apply encoder _ _ _ _ _ addr ok (.inr (.inl rfl)) (Or.inl (by unfold Slot.vote;omega))
    apply voteOff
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
      (voteOff l (by unfold Slot.work Slot.vote;omega))
  exact quietZero _ rfl


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

