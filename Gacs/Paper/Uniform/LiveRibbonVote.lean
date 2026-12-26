module

public import Gacs.Paper.Uniform.LiveRibbonDates

/-! §19.11. Three independently scheduled passes in a clean
work period. Each reads the original source. The vote
installs that packet in the correct window. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def oldLane (k : ℕ) := k < 18 ∨ 22 ≤ k ∧ k < 25
def stable (k : ℕ) := k < 17 ∨ 22 ≤ k ∧ k < 25
def votes (w : Visit) (n r : ℕ) (u : Bool) := n+60*w.s.Q+r*w.runSlice u

variable {y : Wave.Triple s} (run : SpanAt v y n ((bench p s).cycle u) (one p s u a))
include run

theorem passAt (r : ℕ) (small : r < 3) :
    SpanAt v y (votes (bench p s) n r u) ((bench p s).runSlice u) (sideBand r u s p) := by
  let w := bench p s
  have q := Nat.mul_le_mul_right (w.runSlice u) (show r+1 ≤ 3 from small)
  rw [Nat.succ_mul] at q
  have r₀ : 60*w.s.Q+r*w.runSlice u + w.runSlice u ≤ w.cycle u := by
    unfold Visit.cycle;omega
  unfold votes
  rw [Nat.add_assoc]
  exact run.piece _ _ _ r₀ (fun i t e => atPass (visitAt p s i) u a r t small e)

theorem finalVote :
    Series v y (n+voteAt (bench p s) u) s.next.Q (modify (votedSlot u) (voteAct 19)) := by
  have b : voteAt (bench p s) u + s.next.Q ≤ (bench p s).cycle u := by
    have g := tail (bench p s) u
    unfold shiftAt backAt at g
    exact (Nat.le_add_right _ _).trans g
  apply run.segment _ _ b
  intro i t e
  rw [one,show voteAt (bench p s) u = voteAt (visitAt p s i) u by rfl,atVote _ _ _ _ e]
  exact installs_vote _ _

theorem back :
    Interval v y (n+backAt (bench p s) u) (60*s.next.Q)
      (fun t => spread s.next a (votedSlot u) (firstSlot s.next u) t true) :=
  run.legSegment _ _ (tail (bench p s) u) _ (fun i t e => atBack (visitAt p s i) u a t e)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem three (r : ℕ) (small : r ≤ 3) :
    HeldOn v d x (n+60*s.next.Q) (votes (bench p s) n r u) oldLane ∧
    ∀ j < r, tray v d x (votes (bench p s) n r u) (Slot.check j) (firstSlot s.next u) =
      tray v d x (n+60*s.next.Q) (firstTarget u) (firstSlot s.next u) := by
  have high : enough s.next (firstSlot s.next u) := (firstFits s.next u).endAt
  induction r with
  | zero =>
    rw [votes,Nat.zero_mul,Nat.add_zero]
    exact ⟨HeldOn.same _ _ _ _ _,fun j e => False.elim (by omega)⟩
  | succ r ih =>
    let w := bench p s
    let t := votes w n r u
    have step := leaves (passAt run r small) small h reads md cd room le_rfl
    have plus : votes w n (r+1) u = t+w.runSlice u := by
      unfold t votes;rw [Nat.succ_mul r, ← Nat.add_assoc]
    have earlier := ih (by omega)
    rw [plus]
    refine ⟨earlier.1.next (step.limit ?_),?_⟩
    · intro k _ e
      unfold away Slot.check Slot.decoded Slot.plUpdate
      unfold oldLane at e
      omega
    intro j e
    by_cases fresh : j = r
    · subst j
      exact (checked (passAt run r small) small h reads md cd room).trans
        (earlier.1.lanes _ (by cases u <;> decide) (by unfold oldLane;cases u <;> decide) _ high)
    have old : away r (Slot.check j) := by
      unfold away Slot.check Slot.decoded Slot.plUpdate;omega
    exact (step.lanes _ (by unfold Slot.check;omega) old _ high).trans (earlier.2 j (by omega))

theorem votedAt :
    HeldOn v d x (n+60*s.next.Q) (n+backAt (bench p s) u) stable ∧
    tray v d x (n+backAt (bench p s) u) (votedSlot u) (firstSlot s.next u) =
      tray v d x (n+60*s.next.Q) (firstTarget u) (firstSlot s.next u) := by
  let w := bench p s
  have e := three run h reads md cd room 3 le_rfl
  rw [show votes w n 3 u = n+voteAt w u by unfold votes voteAt;rw [Nat.add_assoc]] at e
  have t := finalVote run
  rw [backAt,← Nat.add_assoc]
  refine ⟨(e.1.limit ?_).next (rails h reads md cd room t ?_),?_⟩
  · unfold stable oldLane;intros;omega
  · intro k _ free
    have l : k ≠ votedSlot u := by
      unfold stable at free;unfold votedSlot Slot.updated Slot.refresh;split <;> omega
    exact ite_eq_right l
  have g := voted h reads md cd room t (by have := (stages s.next).1;omega)
    (k:=votedSlot u) (a:=19) (by cases u <;> decide) (by decide)
    (z:=firstSlot s.next u) (firstFits s.next u).endAt (ite_eq_left rfl)
    (by
      intro l a b
      have r : l ≠ votedSlot u := by unfold votedSlot Slot.updated Slot.refresh;split <;> omega
      exact ite_eq_right r)
    ((e.2 1 (by decide)).trans (e.2 0 (by decide)).symm)
    ((e.2 2 (by decide)).trans (e.2 0 (by decide)).symm)
  exact g.trans (e.2 0 (by decide))

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
