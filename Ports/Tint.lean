module

public import Ports.Voice
public import Ports.Sent
public import Gacs.Paper.Frontier.CaptureHue

/-! CLAUDE_1, 24 December 2026. §§18, 19.5, 21.4. **The mark of contact and the colors of two rows.** Two next-level colonies touch when they stand side by
side in one color. The color of a visible letter is the color of the row from which it was captured, and the row keeps it. So the mark can be read from
the cells of the two rows. This is the one form of the mark for the mail and for the task's input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Gap15
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {q : Six.Schedule (completed e).window}
  {a b f s t : Time} {k : Bool} {o : ℤ} {i : ℕ}

/-- **The mark of contact** on side `k` for a colony at `o`: it stands next to the task, and its row has the color of the captured row of the task. -/
def flush (e : j.Task) (k : Bool) (o : ℤ) (t : Time) : Bool :=
  decide (o = Ten.shift e.x k j.s.next.B ∧ rowHue j e.x e.u = rowHue j o t)

/-- Two occupied next-level letters fit when their colors agree. -/
theorem fits_next {y z : j.U.S} (u : j.U.L.present y) (v : j.U.L.present z) : j.U.L.fits y z ↔ j.hueOf y = j.hueOf z :=
  ⟨j.hueOf_fits,fun h => (Tower.fits_iff (p:=(Assembly.receiver.design g).toTower) (j.n+1) u v).mpr (.inr h)⟩

/-- An occupied captured word has the color of its row. -/
theorem content_hue (on : j.U.L.present (content j.r.tracks (block j.s j.L j.h o f))) :
    j.hueOf (content j.r.tracks (block j.s j.L j.h o f)) = rowHue j o f := by
  have old : (letter j.r.tracks (block j.s j.L j.h o f)).2.1.kind ≠ .vac := fun gone =>
    on ((content_kind (Ribbon.receiver305 g) j).trans gone)
  exact congrArg j.hueOf (content_dye (Ribbon.receiver305 g) j old)

/-- What a colony beside the task shows is the word of its latest capture. -/
theorem shown_content (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Ten.nearSide j.s.next.B e.x k o)
    (early : t ∈ Set.Ioo e.u e.v) (cur : currentWord j.r j.h o f t) :
    decoded j.r j.h o t = content j.r.tracks (block j.s j.L j.h o f) := by
  obtain ⟨z,base,zt,alive,stamp⟩ := cur.1.2.2.2 t ⟨cur.1.2.1,le_rfl⟩
  obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline stamp
  have valid : m ∈ choices j.r j.h o ⌊t⌋₊ := (in_choices ..).mpr ⟨zt,alive,stamp⟩
  have finalStamp := Nineteen.latest j.r j.h o j.gridline t ⟨m,valid⟩
  have atRead := MailTime.Floor.stampWord g j e init wide near early finalStamp
  have pick := cur.earlier (base.trans (Nat.cast_le.mpr (Finset.le_max' _ _ valid))) finalStamp.1
  exact atRead.trans (retained_at j.gridline pick)

/-- The letter of the task has the color of its captured row. -/
theorem task_hue (init : j.startBirth) (time : t ∈ Set.Ico e.u e.v) :
    j.U.L.present (decoded j.r j.h e.x t) ∧ j.hueOf (decoded j.r j.h e.x t) = rowHue j e.x e.u := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have on : j.U.L.present (decoded j.r j.h e.x e.u) := e.event.2.1
  have word : decoded j.r j.h e.x e.u = content j.r.tracks (block j.s j.L j.h e.x e.u) :=
    e.before.2.2.trans (Nineteen.retained_at j.gridline cap.self)
  have same := beforeNext j e time
  exact ⟨(congrArg j.U.L.present same).mpr on,(congrArg j.hueOf (same.trans word)).trans (content_hue ((congrArg j.U.L.present word).mp on))⟩

/-- A row under quiet guards keeps its color. -/
theorem hue_steady (row : ∀ t ∈ Set.Icc a b, members j.r j.h o t)
    (tests : ∀ t ∈ Set.Icc a b, guard j.M j.h (point j o (Desk.inkAt j.s)) t true) (ht : t ∈ Set.Icc a b) : rowHue j o t = rowHue j o a :=
  run_hue (j:=j) (x:=point j o (Desk.inkAt j.s)) ⟨j.ground,ht.1,fun s hs => ((row s ⟨hs.1,hs.2.trans ht.2⟩).2.2 _ (ink_on (Ribbon.receiver305 g) j)).2,
    fun s hs => tests s ⟨hs.1,hs.2.trans ht.2⟩⟩

/-- The task's own row keeps the color of its capture: the pivot carries it. -/
theorem own_hue (q : Six.Schedule (completed e).window) (init : j.startBirth) (row : members j.r j.h e.x t) (ht : t ∈ Set.Icc e.u q.summit) :
    rowHue j e.x t = rowHue j e.x e.u :=
  hue_kept (ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt q.above.core.inner.2)
    (Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event).1.2.2.1 row.1 q.above.life ht

/-- The cells of a colony beside the task lie around the task. -/
theorem side_around (side : Ten.nearSide j.s.next.B e.x k o) (hi : i < j.s.Q) : Shelter.around e (point j o i) := by
  have w : (j.s.next.B:ℤ) = j.s.B*j.s.Q := by
    have h : j.s.next.B = j.s.B*j.s.Q := (limits j.s).1.trans (Nat.mul_comm _ _)
    rw [h]; push_cast; rfl
  have a : (i:ℤ)*j.s.B ≤ j.s.B*j.s.Q := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) (Int.natCast_nonneg _)
  have a0 : (0:ℤ) ≤ (i:ℤ)*j.s.B := by positivity
  have pt : point j o i = o+(i:ℤ)*j.s.B := rfl
  refine Shelter.around_of ?_ ?_ <;> rw [pt] <;>
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> omega

/-- **The mark stands still** while a steady colony stands beside the task under quiet guards. -/
theorem flush_steady (side : Ten.nearSide j.s.next.B e.x k o) (row : ∀ t ∈ Set.Icc a b, members j.r j.h o t)
    (quiet : ∀ x, Shelter.around e x → ∀ t ∈ Set.Icc a b, guard j.M j.h x t true) (ht : t ∈ Set.Icc a b) : flush e k o t = flush e k o a := by
  unfold flush
  rw [hue_steady row (quiet _ (side_around side (ink_on (Ribbon.receiver305 g) j))) ht]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.shown_content
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.task_hue
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.own_hue
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.flush_steady
