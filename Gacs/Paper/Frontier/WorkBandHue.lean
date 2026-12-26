module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandPaint
public import Gacs.Paper.S17.ClockMembers

/-! One passage has one physical color. The members of a full row agree by the sibling test, and a member keeps its color
as long as it stays occupied. The decoder paints a letter with the color of the cell at the color address. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Desk Template Live.Parity
open Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3200

section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi t u : Time} {pivot i : ℕ} {r : Fin 3}

theorem run_hue {x : ℤ} (run : MemberRun j.A x u t) : (j.markAt x t).color = (j.markAt x u).color := by
  obtain ⟨p⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have bit := j.earlier_bit p run j.retained (n:=p.n) le_rfl
  rwa [p.last] at bit

theorem Passage.rowHue_eq (b : Passage j o lo hi pivot r) (on : Desk.inkAt j.s < j.s.Q)
    (time : t ∈ Set.Icc lo hi) : rowHue j o t = rowHue j o lo :=
  run_hue ((b.run on).during le_rfl time.1 time.2)

theorem Passage.painted (b : Passage j o lo hi pivot r) (on : Desk.inkAt j.s < j.s.Q) :
    Loading.painted j o lo hi r (rowHue j o lo) := fun _ date _ _ => b.rowHue_eq on date

theorem members_hue (row : members j.r j.h o t) (ink : Desk.inkAt j.s < j.s.Q) (on : i < j.s.Q) :
    (stateRow j.r j.h o t i).color = rowHue j o t :=
  (same_color row.1.1 on).trans (same_color row.1.1 ink).symm
end

section
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {t : Time}

theorem ink_on : Desk.inkAt j.s < j.s.Q := by
  have small : Desk.inkAt j.s < Binary.width j.s.next := Eval.ink_width j.s.next
  have wide : Binary.width j.s.next + (Desk.slots Access.fixed j.s).utility + 1 ≤ Height.checks j.s*(54*j.s.P) := a.space j.n
  have all := Height.header j.s a.scale
  have part := Nat.mul_le_mul_right (54*j.s.P) (Nat.le_add_right (Height.checks j.s) 8)
  omega

theorem hue_row : j.r.tracks.hue (block j.s j.L j.h o t) = rowHue j o t := dite_eq_left (ink_on a j)

/-- An occupied word is its letter in the color of the cells. -/
theorem content_dye (old : (letter j.r.tracks (block j.s j.L j.h o t)).2.1.kind ≠ .vac) :
    content j.r.tracks (block j.s j.L j.h o t) = Upper.dye (rowHue j o t) (letter j.r.tracks (block j.s j.L j.h o t)) :=
  (congrArg (fun c => Upper.stain c (letter j.r.tracks (block j.s j.L j.h o t))) (hue_row a j)).trans (Upper.stain_live old)

theorem content_kind : (content j.r.tracks (block j.s j.L j.h o t)).2.1.kind =
    (letter j.r.tracks (block j.s j.L j.h o t)).2.1.kind := Upper.stain_kind _ _
end
end
end Gacs.Paper.Frontier.WorkBand
