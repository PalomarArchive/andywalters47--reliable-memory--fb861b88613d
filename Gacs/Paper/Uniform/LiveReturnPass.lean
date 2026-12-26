module

public import Gacs.Paper.Uniform.LiveReturnRead

/-! §19.11. One complete pass, including overlay, three old
inputs, the post, all intervening gates, read-back and the final
re-encoding. A second command writes exactly its own check. -/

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

def KeepPair (v : Literal p m) (d : Seed s) (x : ℤ) (a b : ℕ) := HeldOn v d x a b (fun k => k = Slot.util)

theorem keptWire (u : KeepPair v d x n₀ n₁) (y : Wave.Triple s) (j : Box s.next) :
    onWire v y d x n₁ j = onWire v y d x n₀ j := by
  unfold onWire
  cases (targetOrder v y).offer j with
  | some q => exact u.pieces q
  | none => exact u.lanes _ (by decide) rfl _ (Recover.space j)

theorem lowHome (r : ℕ) : other r Slot.util := by
  refine ⟨ReadBack.home,?_⟩
  unfold Slot.util Slot.check;omega

theorem oldCandidate (e : r₀ < r) (limit : r < 3) : other r (Slot.check r₀) :=
  ⟨candidate (by omega),by unfold Slot.check;omega⟩

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem passResult (e : r < 3) (run : PaidPass v y n r) :
    HeldOn v d x n (n+(bench p s).passCost) (other r) ∧
    ∀ q j, (targetOrder v y).fromMail = some (q,j) →
      tray v d x (n+(bench p s).passCost) (Slot.check r) 0 = onWire v y d x n j := by
  have lo := postFacts h reads md cd room run
  have mid := readResult h reads md cd room e (readJobs run)
  rw [Nat.add_assoc n] at mid
  have tail := keepTail run h reads md cd room e
  have z : HeldOn v d x n (n+beforeRead (bench p s)) (other r) :=
    lo.1.limit (fun _ _ a => a.1)
  refine ⟨(z.next mid.1).next (tail.limit (fun _ _ a => a.1)),?_⟩
  intro q j f
  exact (tail.lanes _ (by unfold Slot.check;omega) (candidate e) _ (Repair.fitsAt _).1).trans
    ((mid.2 q j f).trans (lo.2 j))


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
