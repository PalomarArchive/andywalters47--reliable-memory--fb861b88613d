module

public import Gacs.Paper.Control.Fields

/-! §§12.9,13.1–2,20.4. The transfer gate excludes both ends of the Doomed reserve, including the last age. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

variable (i : Input (S s))

theorem doom_stable {a : ℕ} (h : doomPhase s a) : stableFor s .doom a := by
  intro v date
  have eq : v = s.process := by simpa [updates] using date
  subst v
  unfold doomPhase steady at h
  unfold Thirteen.gap
  omega

theorem grow_stable (r : Bool) {a : ℕ} (h : growPhase s a) : stableFor s (.grow r) a := by
  intro v date
  have eq : v = 0 ∨ v = s.process := by simpa [updates] using date
  unfold growPhase steady at h
  unfold Thirteen.gap
  omega

theorem retained (off : ¬doomPhase s (cells i).center.age.val) :
    keepDoom i = (cells i).center.doomed := ite_eq_right off

theorem end_retained (high : s.U-3*s.Q < (cells i).center.age.val) :
    keepDoom i = (cells i).center.doomed :=
  retained i fun u => by have := u.2.2; omega

theorem late_retained (high : s.U-7*s.Q < (cells i).center.age.val) :
    keepDoom i = (cells i).center.doomed :=
  retained i fun u => by have := u.2.2; omega

/-- **A mark never changes by copying.** -/
theorem still_retained : keepDoom i = (cells i).center.doomed :=
  retained i fun u => by
    have q := (stages s).1
    have := u.2.1
    have := u.2.2
    omega

theorem start_retained (_low : (cells i).center.age.val < s.Q) :
    keepDoom i = (cells i).center.doomed := still_retained i

/-- Away from the two member releases, the head matches the growth mask. -/
theorem headDoom_eq (skip : ¬(i.center.2.kind = .member ∧ ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i))) :
    headDoom i = keepDoom i := by
  unfold headDoom keepDoom
  rw [ite_eq_right skip]

theorem headDoom_nonzero (age : (cells i).center.age.val ≠ 0)
    (before : (cells i).center.age.val ≠ s.U-1) (off : ¬cleared i) :
    headDoom i = keepDoom i :=
  headDoom_eq i fun h => before ((h.2.resolve_left age).resolve_right off).1

/-- Before the last 7Q ages no mark is cleared in this way. -/
theorem uncleared (low : (cells i).center.age.val+7*s.Q ≤ s.U) : ¬cleared i :=
  fun h => by
    have q := (stages s).1
    rcases h with h|h
    · have := h.1; omega
    have := h.2.1; omega

/-- A clearing happens in the last 7Q ages. -/
theorem cleared.late (c : cleared i) : s.U < (cells i).center.age.val+7*s.Q := by
  have q := (stages s).1
  rcases c with c|c
  · exact c.1
  have := c.2.1; omega

/-- Before the last two ages a mark is dropped only on reading an unmarked neighbor. -/
theorem cleared.donor (c : cleared i) (early : (cells i).center.age.val+2 < s.U) :
    ∃ j, grantsBit i doomTrack j ∧ ((cells i).side j).doomed = false :=
  c.elim (fun h => h.2) fun h => (h.2.1.not_gt early).elim

theorem headDoom_cleared (c : cleared i) : headDoom i = false := by
  have off : ¬doomPhase s (cells i).center.age.val := fun bad => by
    have := bad.2.2
    have := c.late
    omega
  have mem : i.center.2.kind = .member := by
    rcases c with ⟨_,j,g,_⟩|c
    · exact g.1.2.1
    exact c.1
  unfold headDoom
  rw [ite_eq_right off,ite_eq_left (show i.center.2.kind = .member ∧
    ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i) from ⟨mem,.inr (.inr c)⟩)]

/-- The ages of a clearing are far from the decision. -/
theorem steady_late {a : ℕ} (high : s.U < a+7*s.Q) : steady s a := by
  have q := stages s
  have u : s.U = s.stop+4*s.Q := rfl
  have t : s.stop = s.growing+9*s.Q := rfl
  right
  unfold delta
  omega

/-- A member among marked ones keeps its mark, at the center with a full run of marks on one side. -/
theorem uncleared_marked (all : ∀ j, fieldPort i j → ((cells i).side j).doomed = true)
    (full : (cells i).center.addr.val = center s → ∃ j, (i.center.2.doomDepth j).val = healSpan) : ¬cleared i := by
  rintro (⟨_,j,g,off⟩|⟨_,_,mid,short⟩)
  · exact Bool.false_ne_true (off.symm.trans (all j g.1))
  obtain ⟨j,run⟩ := full mid
  exact short j run

theorem headDoom_zero (mem : i.center.2.kind = .member) (age : (cells i).center.age.val = 0) :
    headDoom i = false := by
  have q := (stages s).1
  have off : ¬doomPhase s (cells i).center.age.val := fun bad => by have := bad.2.1; have := bad.2.2; omega
  unfold headDoom
  rw [ite_eq_right off,ite_eq_left (show i.center.2.kind = .member ∧
    ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i) from ⟨mem,.inl age⟩)]

theorem headDoom_true (mark : headDoom i = true) : keepDoom i = true := by
  unfold headDoom at mark
  unfold keepDoom
  split_ifs at mark ⊢ <;> exact mark

theorem headDoom_false (off : keepDoom i = false) : headDoom i = false :=
  Bool.eq_false_iff.mpr fun mark => Bool.false_ne_true (off.symm.trans (headDoom_true i mark))

theorem headDoom_end (high : s.U-3*s.Q < (cells i).center.age.val)
    (stay : ¬relief i) (off : ¬cleared i) : headDoom i = (cells i).center.doomed :=
  (headDoom_eq i fun h => (h.2.resolve_left (by omega)).elim stay off).trans (end_retained i high)

end
end Gacs.Paper.Control
