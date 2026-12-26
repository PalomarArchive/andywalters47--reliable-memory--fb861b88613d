module

public import Gacs.Paper.Uniform.LiveCodecHeader

/-! §19.11. Each terminal encode supplies its whole new drawer
bank to the proper vote shelf. All older candidates and all old
inputs persist through the next pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

structure Copies (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ)
    (n r : ℕ) : Prop where
  original : Original v d x n y
  copies : ∀ k < r, ∀ j,
    tray v d x n (Slot.vote k) (baseAt j) = selectedWord v y j

theorem mark (e : r < 3) : resident (Slot.vote r) :=
  .inr (by unfold candidate Slot.vote;omega)

theorem Copies.stable (src : Copies v y d x n r) (g : HeldOn v d x n t resident)
    (e : r ≤ 3) : Copies v y d x t r := by
  refine ⟨src.original.keep (g.limit (fun _ _ a => .inl a)),?_⟩
  intro k b j
  exact (g.lanes _ (by unfold Slot.vote;omega) (mark (by omega)) _ (Recover.space j)).trans
    (src.copies k b j)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem encode (run : PaidPass v y n r) (e : r < 3) (src : Original v d x n y)
    (onStage : n = stageAt s p r) :
    HeldOn v d x n (n+(bench p s).passCost) (excluded r) ∧
      ∀ j, tray v d x (n+(bench p s).passCost) (Slot.vote r) (baseAt j) = selectedWord v y j := by
  have w := lastJobs run
  have f := w.direct (Repair.modify (Slot.vote r) (copyAct resultSlot)) (by
    intro i t _
    unfold sweep
    erw [atMark (visitAt p s i) _ r t]
    exact Recover.direct _ _ _ _ _ (by unfold Slot.vote;omega))
  have hi := rails h reads md cd room f (ok:=excluded r)
    (fun _ _ a => ite_eq_right a.2)
  have lo := untouched h reads md cd room run e
  rw [ReadBack.priced,← Nat.add_assoc]
  refine ⟨(lo.limit (fun _ _ a => a.1)).next hi,?_⟩
  intro j
  have z : resultSlot ≠ Slot.vote r := by unfold resultSlot Slot.plUpdate Slot.vote;omega
  refine Eq.trans ?_ (readyResult h reads md cd room run src e j)
  rcases cd with same|⟨prog,setup,r₀,ok⟩
  · exact recode h reads md (.inl same) room f (lengthCode _) (k:=Slot.vote r)
      (by unfold Slot.vote;omega) (a:=resultSlot) (by decide) (Recover.space j)
      (ite_eq_left rfl) (ite_eq_right z) (fun _ _ => straight same _)
  exact reencoded h reads md room ok prog setup e onStage (Recover.space j)

theorem copies (src : Original v d x (done s p) y) (e : r ≤ 3) :
    Copies v y d x (stageAt s p r) r := by
  induction r with
  | zero => rw [stageZero];exact ⟨src,fun _ e => by omega⟩
  | succ r ih =>
    have old := ih (by omega)
    have post := encode h reads md cd room (paid reads.cost e) e old.original rfl
    rw [stageStep]
    have kept : HeldOn v d x (stageAt s p r) (stageAt s p r+(bench p s).passCost) Drawer.old :=
      post.1.limit (fun k _ b => ⟨.inl b,by unfold Drawer.old at b;unfold Slot.vote;omega⟩)
    refine ⟨old.original.keep kept,?_⟩
    intro k l j
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|g
    · exact post.2 j
    have m : excluded r (Slot.vote k) := ⟨mark (by omega),by unfold Slot.vote;omega⟩
    exact (post.1.lanes _ (by unfold Slot.vote;omega) m _ (Recover.space j)).trans
      (old.copies k g j)

theorem readyVote (src : Original v d x (done s p) y) : Copies v y d x (ballots s p) 3 := by
  have b := rails h reads md cd room (preCommit reads.cost) (ok:=resident) (fun _ _ _ => rfl)
  have eq : ballots s p = stageAt s p 3+(bench p s).gap := (Nat.add_assoc _ _ _).symm
  rw [eq]
  exact (copies h reads md cd room src le_rfl).stable b le_rfl


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
