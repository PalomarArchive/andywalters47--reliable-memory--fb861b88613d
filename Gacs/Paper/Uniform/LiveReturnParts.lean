module

public import Gacs.Paper.Uniform.LiveReturnDecode

/-! §19.11. Cut a pass along its actual boundaries. The
same command selected on the real physical line is used throughout. -/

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

def issuePost (v : Literal p m) (y : Wave.Triple s) : TableAt :=
  fun i => (visitAt p s i).stage (targetOrder v y)
def issueDrawers (v : Literal p m) (y : Wave.Triple s) : TableAt :=
  fun i => (visitAt p s i).fillBank (targetOrder v y)
def issueRead (v : Literal p m) (y : Wave.Triple s) (r : ℕ) : TableAt :=
  fun i => (visitAt p s i).readBack (targetOrder v y) r

abbrev PaidPass (v : Literal p m) (y : Wave.Triple s) (n r : ℕ) :=
  SpanAt v y n (bench p s).passCost (sweep v y r)

variable (run : PaidPass v y n r)
include run

theorem firstJobs :
    SpanAt v y n (beforePost (bench p s)) (sweep v y r) := by
  apply run.start _ _ _ (fun _ _ _ => rfl)
  rw [priced]
  unfold afterRead beforeRead afterPost
  omega

theorem stageJobs :
    SpanAt v y (n+beforePost (bench p s)) (posting (bench p s)) (issuePost v y) := by
  apply run.piece
  · rw [priced];unfold afterRead beforeRead afterPost;omega
  intro i t e
  exact atPost (visitAt p s i) (targetOrder v y) r e

theorem bankJobs :
    SpanAt v y (n+afterPost (bench p s)) (bench p s).drawers (issueDrawers v y) := by
  apply run.piece
  · rw [priced];unfold afterRead beforeRead;omega
  intro i t e
  exact atDrawers (visitAt p s i) (targetOrder v y) r e

theorem readJobs :
    SpanAt v y (n+beforeRead (bench p s)) (fetching (bench p s)) (issueRead v y r) := by
  apply run.piece
  · rw [priced];unfold afterRead;omega
  intro i t e
  exact atRead (visitAt p s i) (targetOrder v y) r e

theorem lastJobs :
    SpanAt v y (n+afterRead (bench p s)) (bench p s).code
      (fun i t => sweep v y r i (afterRead (bench p s)+t)) :=
  run.piece _ _ _ (priced _).ge (fun _ _ _ => rfl)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem keepTail (e : r < 3) :
    HeldOn v d x (n+afterRead (bench p s)) (n+(bench p s).passCost) retained := by
  rw [priced,← Nat.add_assoc]
  apply safeOn h reads md cd room (lastJobs run)
  exact fun i t _ => terminal (visitAt p s i) (targetOrder v y) r s e t

theorem keepSweep :
    HeldOn v d x (n+afterPost (bench p s)) (n+beforeRead (bench p s)) drawerSafe := by
  rw [beforeRead,← Nat.add_assoc]
  exact safeOn h reads md cd room (bankJobs run)
    (fun i t _ => drawerGuard (targetOrder v y) p i t)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
