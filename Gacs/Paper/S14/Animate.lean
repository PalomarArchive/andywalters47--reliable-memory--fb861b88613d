module

public import Gacs.Paper.S14.Adapt

/-! Realize the instruction "make x a sibling" on
the fields of D13.6, with the equal ages used on p.145.
The caller selects the new kind (Heal, Grow, Germ-grow).
No assertion about any concurrent write. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (x y : Cell s) (j : Bool)

/-- Equal ages and consecutive raw addresses give
agreement within one work period. -/
theorem age_link (a : x.age = y.age)
    (b : y.addr.val = x.addr.val + sign j) : common x y := by
  have f : centerDist x ≠ centerDist y := by
    unfold centerDist
    rw [b]
    intro h
    rcases abs_eq_abs.mp h with d|d <;> cases j <;> simp [sign] at d <;> omega
  rcases lt_or_gt_of_ne f with h|h
  · left; exact ⟨h,by simp [layer,a]⟩
  · right; exact ⟨h,by simp [layer,a]⟩

/-- The ages at which a mark passes on to a refilled member. Outside this range a member keeps the mark it has,
and a newborn member has none, so a late strike cannot spread one. -/
def marksPass (s : Level) (a : ℕ) := s.process ≤ a ∧ a ≤ s.growing

scoped instance test_marksPass (s : Level) (a : ℕ) : Decidable (marksPass s a) := by
  unfold marksPass; infer_instance

/-- The two kinds born at an extension bid. The old latent occupant
does not determine the new arm's Freeze state (§14.5). -/
abbrev armSeed (k : Kind) :=
  (k = .channel false ∨ k = .growth false) ∨ (k = .channel true ∨ k = .growth true)

def animate (k : Kind) (i : Address s) : Cell s :=
  {x with
    kind := k
    addr := i
    age := y.age
    color := y.color
    doomed := if k = .member then y.doomed && decide (marksPass s y.age.val) else y.doomed
    growing := y.growing
    size := y.size
    dominant := y.dominant
    -- §§14.6, 14.13. A captured germ grows on its donor's stage.
    -- The next boundary cannot be recovered from the size alone.
    stageStart := if k = .germ then y.stageStart else x.stageStart
    stageEnd := if k = .germ then y.stageEnd else x.stageEnd
    frozen := if armSeed k then ⟨0,by decide⟩ else x.frozen}

def compatible (k : Kind) :=
  k.live ∧ y.kind.live ∧ (k = .germ ↔ y.kind = .germ) ∧
  (k = .member → y.kind = .growth j → y.growing j = true) ∧
  (y.kind = .member → k = .growth (!j) → y.growing (!j) = true) ∧
  (along k → along y.kind → k = y.kind)

/-- A marked newborn has a marked donor. -/
theorem animate_marked {k : Kind} {i : Address s} (h : (animate x y k i).doomed = true) :
    y.doomed = true := by
  change (if k = .member then y.doomed && decide (marksPass s y.age.val) else y.doomed) = true at h
  split_ifs at h
  · exact (Bool.and_eq_true_iff.mp h).1
  exact h

theorem animate_member {i : Address s} (h : (animate x y .member i).doomed = true) :
    marksPass s y.age.val := by
  change (if Kind.member = Kind.member then y.doomed && decide (marksPass s y.age.val) else y.doomed) = true at h
  rw [ite_eq_left rfl] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem animate_other {k : Kind} {i : Address s} (h : k ≠ .member) :
    (animate x y k i).doomed = y.doomed := ite_eq_right h

theorem animate_clean {k : Kind} {i : Address s} (h : y.doomed = false) :
    (animate x y k i).doomed = false :=
  Bool.eq_false_iff.mpr fun bad => Bool.false_ne_true (h.symm.trans (animate_marked x y bad))

theorem animation_work {k : Kind} {i : Address s}
    (t : y.addr.val = i.val + sign j) (h : compatible y j k) :
    sameWork (animate x y k i) y j := by
  refine ⟨age_link _ _ j rfl t,t,h.2.2.1,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun a b => ⟨h.2.2.2.1 a b,rfl⟩
  · exact fun a b => ⟨h.2.2.2.2.2 a b,rfl⟩
  · exact fun a b => ⟨h.2.2.2.2.1 a b,rfl⟩
  · exact fun a b => ⟨(h.2.2.2.2.2 b a).symm,rfl⟩

/-- The directed address, same age and copied fields
deliver a genuine sibling at the observation time.
The parent's bit is necessary for member-growth links. -/
theorem animation {k : Kind} {i : Address s}
    (t : y.addr.val = i.val + sign j) (h : compatible y j k) :
    siblings (animate x y k i) y j ∧
    (animate x y k i).age = y.age ∧ (animate x y k i).color = y.color := by
  refine ⟨⟨h.1,h.2.1,Or.inl (animation_work x y j t h),rfl,?_⟩,rfl,rfl⟩
  exact fun _ _ _ _ => ⟨rfl,rfl⟩

/-- Conversely, a member donor with its Growing bit
off cannot obtain the equal-age growth sibling on the
indicated side. -/
theorem needs_permission {k : Kind} {i : Address s}
    (m : y.kind = .member) (v : k = .growth (!j))
    (t : y.addr.val = i.val + sign j)
    (h : siblings (animate x y k i) y j) : y.growing (!j) = true := by
  rcases h.2.2.1 with a|a
  · exact (a.2.2.2.2.1 m v).1
  · exact False.elim (no_both (age_link (animate x y k i) y j rfl t) a.2)

/-- With a legal kind at the new address, copying
Doomed and Growing also preserves C13.3. -/
theorem animate_valid {k : Kind} {i : Address s}
    (v : valid y) (a : Twelve.legal (animate x y k i).toHead) :
    valid (animate x y k i) := ⟨a,fun h => v.2 (animate_marked x y h)⟩

end
end Gacs.Paper.Fourteen
