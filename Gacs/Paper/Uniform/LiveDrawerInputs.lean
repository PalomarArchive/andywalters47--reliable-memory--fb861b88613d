module

public import Gacs.Paper.Uniform.LiveDrawerPrefix

/-! §19.11. Every one of the three decoded arguments is
present at its old-argument location until the drawer sweep. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : SpanAt v y n (beforePost (bench p s)) (sweep v y r))
include run

theorem initialSteps (small : N ≤ beforePost (bench p s)) : HeldOn v d x n (n+N) resident := by
  apply safeOn h reads md cd room (run.start N _ small (fun _ _ _ => rfl))
  intro i t b
  exact (avoids (visitAt p s i) (targetOrder v y) r s none (b.trans_le small)).limit
    (fun _ _ e => .inl e)

theorem decoding (side : Option Bool) (e : Repair.enough s.next z) :
    tray v d x (n+beforePost (bench p s)) (Live.home side) z =
      tray v d x n (inputAt side) z := by
  let u := bench p s
  let a := target u side
  let b := Drawer.endAt u side
  let f := beforePost (bench p s)
  have pri : b ≤ f := inPrefix _ _
  have ba : b = a+u.code := rfl
  have lo := initialSteps h reads md cd room run (N:=a) (show a ≤ f by omega)
  have pos := away side
  have low := inputLimits side
  unfold reserved resident old candidate at pos
  have copy := run.segment a u.code pri (Repair.modify (Live.home side) (copyAct (inputAt side)))
    (by
      intro i t g
      unfold sweep
      erw [decodeAt (visitAt p s i) _ _ side g]
      exact Recover.direct _ _ _ _ _ (by omega))
  have sep : inputAt side ≠ Live.home side := by
    rw [whereAt];unfold Slot.arg;omega
  have into := recode h reads md cd room copy (lengthCode u) (k:=Live.home side) (by omega)
    (a:=inputAt side) (by omega) e (ite_eq_left rfl) (ite_eq_right sep)
    (immediate (off:=a) run pri (lengthCode u) (by
      intro i t g;unfold sweep;erw [decodeAt (visitAt p s i) _ _ side g]
      exact Repair.decode cd rfl _ _))
  have tail : HeldOn v d x (n+b) (n+b+(f-b)) (fun k => k = Live.home side) := by
    apply safeOn h reads md cd room (run.piece b (f-b) (fun i t => sweep v y r i (b+t))
      (show b+(f-b) ≤ f by omega) (fun _ _ _ => rfl))
    intro i t w
    exact (avoids (visitAt p s i) (targetOrder v y) r s side (show b+t < f by omega)).limit
      (fun _ _ y => .inr ⟨y,Nat.le_add_right b t⟩)
  have eq : n+beforePost (bench p s) = n+b+(f-b) := by change n+f = _;omega
  rw [eq,tail.lanes _ (by omega) rfl z e,ba,← Nat.add_assoc,into]
  exact lo.lanes _ (by omega) (.inl low) z e


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
