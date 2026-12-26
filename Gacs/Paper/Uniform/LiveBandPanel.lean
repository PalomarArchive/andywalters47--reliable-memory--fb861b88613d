module

public import Gacs.Paper.Uniform.LiveBandGuards

/-! §19.11. Both bands of every saved candidate survive the later passes and the gap preceding commit. Neither vote overwrites redundancy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


theorem spare (u : Visit) {w ℓ : ℕ} (C : Command u.s w ℓ) (s : Level) :
    untouched s (u.commit C) Slot.redun := by
  apply gate
  intro o l h w
  cases C.fromMail.isSome <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact ⟨l,by simpa only [Mail.code,Orders.majority,Orders.act,Mail.equality,
        show Slot.redun ≠ Slot.hold by decide,false_and,ite_false] using w⟩
  exact ⟨l,by simpa only [Mail.code,Orders.majority,Orders.act,Mail.equality,
        show Slot.redun ≠ Slot.hold by decide, show Slot.redun ≠ Slot.updated by decide,
        false_and,ite_false] using w⟩

theorem beforeBallot (f : Funded v (task y)) :
    SpanAt v y (stageAt s p 3) (bench p s).gap (fun _ _ => blank) := by
  apply (runJobs f).piece
  · unfold afterRestore restoreAt resumeAt commitAt endPass;omega
  exact fun i _ b => waiting (visitAt p s i) (targetOrder v y) b

theorem counting (f : Funded v (task y)) :
    SpanAt v y (ballots s p) s.next.Q (fun _ _ => (bench p s).commit (targetOrder v y)) := by
  apply (runJobs f).piece _ (bench p s).s.Q
  · unfold afterRestore restoreAt resumeAt;omega
  exact fun i _ b => atCommit (visitAt p s i) (targetOrder v y) b

theorem afterBallot (f : Funded v (task y)) :
    SpanAt v y (resume s p) (bench p s).gap (fun _ _ => blank) := by
  apply (runJobs f).piece
  · unfold afterRestore restoreAt;omega
  exact fun i _ b => resting (visitAt p s i) (targetOrder v y) b

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem submitted (l : outside k) (e : a ≤ 3)
    (f : ∀ j, a ≤ j → j < 3 → k ≠ Slot.check j ∧ k ≠ Slot.vote j) :
    Stays v d x (stageAt s p a) (ballots s p) k := by
  have low : k < 30 := by unfold outside at l;omega
  have acc (j : ℕ) (lo : a ≤ j) (hi : j ≤ 3) :
      Stays v d x (stageAt s p a) (stageAt s p j) k := by
    induction j, lo using Nat.le_induction with
    | base => exact same _ _ _ _ _
    | succ j lo ih =>
      rw [stageStep]
      refine (ih (by omega)).next (holds h reads md cd room low (paid reads.cost hi) ?_)
      exact fun i t _ => pass s (visitAt p s i) (targetOrder v y) l t
        (f j lo hi).1 (f j lo hi).2
  have eq : ballots s p = stageAt s p 3 + (bench p s).gap := (Nat.add_assoc _ _ _).symm
  rw [eq]
  exact (acc 3 e le_rfl).next (holds h reads md cd room low (beforeBallot reads.cost)
    (fun _ _ _ => idle _ _))

theorem waited (l : k < 30) : Stays v d x (resume s p) (loading s p) k := by
  have eq : loading s p = resume s p+(bench p s).gap := (Nat.add_assoc _ _ _).symm
  rw [eq]
  exact holds h reads md cd room l (afterBallot reads.cost) (fun _ _ _ => idle _ _)

theorem saved : Stays v d x (done s p) (loading s p) Slot.redun := by
  have prev := submitted h reads md cd room (k:=Slot.redun)
    (Or.inl (by decide)) (a:=0) (by decide)
    (fun _ _ _ => by unfold Slot.redun Slot.vote Slot.check;omega)
  rw [stageZero] at prev
  have mid := holds h reads md cd room (by decide : Slot.redun < 30)
    (counting reads.cost) (fun _ _ _ => spare _ _ _)
  rw [show ballots s p+s.next.Q = resume s p from Nat.add_assoc _ _ _] at mid
  exact (prev.next mid).next (waited h reads md cd room (by decide))


end
end Gacs.Paper.Uniform.Live.Parity.Bands

