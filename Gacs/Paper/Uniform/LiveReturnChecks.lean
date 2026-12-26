module

public import Gacs.Paper.Uniform.LiveReturnCalendar

/-! §19.11. Earlier check candidates survive all later passes,
including the complete drawer sweeps. Each uses the post from
the same original stack or the old central argument. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

structure Checks (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ)
    (n r : ℕ) : Prop where
  sources : KeepPair v d x (done s p) n
  writes : ∀ q j, (targetOrder v y).fromMail = some (q,j) → ∀ l < r,
    tray v d x n (Slot.check l) 0 = onWire v y d x (done s p) j

theorem Checks.transit (c : Checks v y d x n r) (held : HeldOn v d x n t retained)
    (e : r ≤ 3) : Checks v y d x t r := by
  have z : KeepPair v d x n t :=
    held.limit (fun k _ h => h.symm ▸ ReadBack.home)
  refine ⟨HeldOn.next c.sources z,?_⟩
  intro q j a l b
  have l₀ : l < 3 := by omega
  exact (held.lanes _ (by unfold Slot.check;omega) (candidate l₀) _ (Repair.fitsAt _).1).trans
    (c.writes q j a l b)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem allChecks (small : r ≤ 3) : Checks v y d x (stageAt s p r) r := by
  induction r with
  | zero =>
    rw [stageZero]
    exact ⟨HeldOn.same _ _ _ _ _,fun _ _ _ _ e => by omega⟩
  | succ r ih =>
    have old := ih (by omega)
    have res := passResult h reads md cd room small (paid reads.cost small)
    rw [stageStep]
    have safe : KeepPair v d x (stageAt s p r) (stageAt s p r+(bench p s).passCost) :=
      res.1.limit (fun _ _ e => e.symm ▸ lowHome r)
    refine ⟨HeldOn.next old.sources safe,?_⟩
    intro q j a l b
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|z
    · exact (res.2 q j a).trans (keptWire old.sources y j)
    exact (res.1.lanes _ (by unfold Slot.check;omega) (oldCandidate z small) _
      (Repair.fitsAt _).1).trans (old.writes q j a l z)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
