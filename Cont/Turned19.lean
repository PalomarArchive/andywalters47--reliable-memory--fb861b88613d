module

public import Cont.Turned18

/-! **The pin of a member and the watch depth**, one call. Unfolded from `Control.writeCore`, `freezeStep`, `pinWrite`,
`blindPulse`, `discrepancy`, `leftNearer`, `receives`, `clearPulse`, `propped`, `lacks`, `depthStep`.

The new pin of a live cell (`writeCore`):
* centre not a member: blank (`blank_call`). An arm cell never carries a pin after its first call, and a Finish writes a blank
  pin.
* centre a member: `(freezeStep i).pin`. It is nonzero exactly in these cases, in this order (`freeze_split`):
  1. `blindPulse dir`: the side dir is exposed (no sibling there, and the centre is not at a legitimate end) and not adjacent;
  2. `discrepancy dir`: exposed, and the side is not time-consistent with the centre;
  3. `leftNearer` / `receives true`: a side is adjacent, a SIBLING, and carries a running pin which points to the centre
     (`receives dir := paired dir ∧ running (side dir).frozen ∧ points (side dir).frozen dir`);
  4. the old pin of the centre is kept (`clearPulse`);
  5. `lacks dir`: the March counter is at most `pause`, and the depth toward dir is below `healSpan` and below
     `roomAt addr dir` (the cells from the address to the end of the colony, the end included).

`cold_call`: with the old pin 0, none of 1,2 (an exposed side is adjacent and time-consistent), no 3, no 5, the new pin is 0.
So a pin reaches a member from outside only through a side which is its sibling: at an end of the row this is a statement
on the cell at pitch -1 or Q (it must be adjacent, a sibling of the end member, and carry a running pin pointing into the row).

`depth_call`: the new depth toward dir is at least min(healSpan, r), if the old one is, and either the centre is an end cell on
that side and r ≤ 1, or the side is a sibling with depth at least min(healSpan, r-1). The branch `lastCount` (the side shows
the last call of its countdown: the new value is the smaller of the old depth and the copy) is included. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- A live cell which is not a member gets a blank pin. -/
theorem blank_call (f : Follows i d) (l : i.center.2.kind.live) (nm : i.center.2.kind ≠ .member) (lv : d.kind.live) :
    d.repair.frozen.val = 0 := by
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_repair]
  change (writeCore i _).val.frozen.val = 0
  simp only [writeCore,ite_eq_right nm,ite_eq_left l]
  exact Fourteen.blank_val

/-- **One call keeps a member free of a pin.** -/
theorem cold_call (f : Follows i d) (m : i.center.2.kind = .member) (lv : d.kind.live)
    (c0 : (cells i).center.frozen.val = 0)
    (ex : ∀ dir, exposed (cells i) dir →
      i.adjacent dir = true ∧ consistentTime (cells i).center ((cells i).side dir))
    (rc : ∀ dir, ¬receives (cells i) dir) (lk : ∀ dir, ¬lacks i dir) : d.repair.frozen.val = 0 := by
  have h : d.repair.frozen = (freezeStep i).pin := by
    rw [f.freeze m lv,← pinWrite_eq]
    rfl
  rw [h,freeze_split]
  split_ifs with b1 b2 d1 d2 l r
  · exact (b1.2 (ex _ b1.1).1).elim
  · exact (b2.2 (ex _ b2.1).1).elim
  · exact (d1.2 (ex _ d1.1).2).elim
  · exact (d2.2 (ex _ d2.1).2).elim
  · exact (rc _ l.1).elim
  · exact (rc _ r).elim
  · rw [lackSide_none i lk]
    change (clearPulse (frost (pulseRead i).center i.center.2.thawWait)).pin.val = 0
    by_contra kept
    have e := (clear_kept (z := frost (pulseRead i).center i.center.2.thawWait) kept).2
    exact kept (by rw [e]; exact c0)

/-- **One call keeps the watch depth.** -/
theorem depth_call (f : Follows i d) (lv : d.kind.live) (dir : Bool) (r : ℕ)
    (old : min healSpan r ≤ (i.center.2.depth dir).val)
    (en : endCell dir (read i).center.toHead → r ≤ 1)
    (inn : ¬endCell dir (read i).center.toHead →
      paired (cells i) dir ∧ min healSpan (r-1) ≤ ((i.side dir).2.depth dir).val) :
    min healSpan r ≤ (d.repair.depth dir).val := by
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_repair]
  change _ ≤ (depthStep i dir).val
  unfold depthStep
  have hk : observesRear (read i) dir → min healSpan r ≤
      min (i.center.2.depth dir).val (count (((read i).side dir).depth dir).val.succ).val := fun o => by
    have hs : min healSpan (r-1) ≤ (((read i).side dir).depth dir).val := (inn o.2).2
    refine le_min old ?_
    change _ ≤ min healSpan (max 1 (((read i).side dir).depth dir).val.succ)
    omega
  have h1 : ¬observesRear (read i) dir → min healSpan r ≤ (count 1).val := fun o => by
    change _ ≤ min healSpan (max 1 1)
    by_cases e : endCell dir (read i).center.toHead
    · have := en e
      omega
    · exact (o ⟨(inn e).1,e⟩).elim
  -- The branches: the rear shows its last countdown call (the smaller of the old depth and the copy), the plain copy, no
  -- rear. The first branch is absent on a base without `lastCount`; the second component below is `hk` again, so that
  -- each alternative is in use on both bases.
  refine (And.intro ?_ fun o => ?_ : _ ∧ (observesRear (read i) dir → min healSpan r ≤
    min (i.center.2.depth dir).val (count (((read i).side dir).depth dir).val.succ).val)).1
  split_ifs with o
  all_goals first | exact hk o | exact (hk o).trans (min_le_right _ _) | exact h1 o

end call
end
end Gacs.Paper.SteadyBirth
