module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Gap15.ClockVoteTrace

/-! G · §16.4 → §§19–20. A full run from a fresh low reading to the first high row crosses Process at every address. A local observation comes from its vote or a later transfer from a neighbor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

theorem margin (s : Level) (room : 400000000 ≤ s.plan.R) :
    400000000*s.Q ≤ s.process ∧ s.process+400000000*s.Q ≤ s.U := by
  have pos : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have paid := Nat.mul_le_mul_right s.Q (room.trans (Nat.le_mul_of_pos_right _ pos))
  have left : s.plan.R*s.Q ≤ s.process := by
    refine le_trans ?_ (show s.plan.K*s.plan.R*s.next.P*s.Q ≤ s.process from le_add_self)
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left _ s.plan.positive).trans (Nat.le_mul_of_pos_right _ pos)
  exact ⟨(Nat.mul_le_mul_right s.Q room).trans left,
    (Nat.add_le_add_left paid s.process).trans (show s.growing ≤ s.U from
      (show s.growing ≤ s.stop from le_self_add).trans le_self_add)⟩

variable (strip : j.RimStrip o a b m) (on : k < j.s.Q)
include strip on

theorem column (time : a+j.s.high ≤ b) : MemberRun j.A (Nineteen.place j.s o k) a b := by
  have ab : a ≤ b := le_self_add.trans time
  exact
    ⟨j.ground,ab,fun t h => ((strip.rows t h).2.2 k on).2,strip.safe k on⟩

theorem notCut (time : a+j.s.high ≤ b) :
    ∀ t ∈ Set.Icc a b, ageAt j (Nineteen.place j.s o k) t < j.s.U-1 := by
  intro t h
  rcases h.2.eq_or_lt with rfl|l
  · exact (strip.before_cut on time le_rfl).2
  exact lt_trans (Nat.lt_succ_self _) (whole_early (strip.rows t h) strip.inside on
    (strip.low _ ⟨h.1,l⟩))

/-- Strictly inside a strip no pitch is in its last two ages. -/
theorem notLast : ∀ t ∈ Set.Ico a b, ageAt j (Nineteen.place j.s o k) t+2 < j.s.U := by
  intro t h
  have early : ageAt j (Nineteen.place j.s o k) t+1 < j.s.U-1 :=
    whole_early (strip.rows t ⟨h.1,h.2.le⟩) strip.inside on (strip.low _ h)
  omega

theorem below (room : 400000000 ≤ j.s.plan.R) (start : lowRow j.r j.h o a)
    (time : a+j.s.high ≤ b) : ageAt j (Nineteen.place j.s o k) a + 1 < j.s.process := by
  have ab : a ≤ b := le_self_add.trans time
  have sz := patch_size (s:=j.s) room
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (strip.rows a ⟨le_rfl,ab⟩).2.1 (by omega : j.s.Q/2 < j.s.Q) k on (by omega) (by omega)
  change 4*(stateRow j.r j.h o a (j.s.Q/2)).age.val ≤ 3*j.s.Q at start
  change (stateRow j.r j.h o a k).age.val + 1 < j.s.process
  have := (margin j.s room).1
  omega

theorem above (room : 400000000 ≤ j.s.plan.R) (late : ¬j.belowAt o m b)
    (time : a+j.s.high ≤ b) : j.s.process < ageAt j (Nineteen.place j.s o k) b := by
  have ab : a ≤ b := le_self_add.trans time
  have first := Nat.lt_of_succ_lt strip.inside.2
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows b ⟨ab,le_rfl⟩).2.1
    on m first (by omega) (by omega)
  change j.s.process < (stateRow j.r j.h o b k).age.val
  have := (margin j.s room).2
  have sz := (stages j.s).1
  unfold belowAt at late
  omega

theorem coreRun (room : 400000000 ≤ j.s.plan.R)
    (start : lowRow j.r j.h o a) (time : a+j.s.high ≤ b)
    (late : ¬j.belowAt o m b) :
    origin j (Nineteen.place j.s o k) a b (stateRow j.r j.h o b k).doomed :=
  traverse (column strip on time) (notCut strip on time) (notLast strip on)
    (Nat.lt_trans (Nat.lt_succ_self _) (below strip on room start time))
    (above strip on room late time)

end Ballot
end Stage

end
end Gacs.Paper.Frontier
