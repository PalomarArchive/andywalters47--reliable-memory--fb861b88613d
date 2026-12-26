module

public import Gacs.Paper.Uniform.LiveDrawerBank

/-! §19.11. The requirements for all three arguments and the
post are consequences of the previous physical passes. No operand
or pointer is supplied by the caller. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

structure Original (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (y : Wave.Triple s) : Prop where
  sources : ∀ a : LaneSource s.next, tray v d x n (inputAt a.1) (baseAt (s:=s) a.2) =
    Command.source (oldPack y) a
  pieces : ∀ q, Repair.field v d x n q = (oldPack y).center (payloadAt q)

theorem Original.keep (src : Original v d x n y) (g : HeldOn v d x n t old) :
    Original v d x t y := by
  refine ⟨fun a => ?_,fun q => (g.pieces q).trans (src.pieces q)⟩
  have b := originBound a.1
  exact (g.lanes _ (by unfold old at b;omega) b _ (Recover.space a.2)).trans (src.sources a)

theorem small {k : ℕ} (e : resident k) : k < 8 := by unfold resident old candidate at e;omega

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : PaidPass v y n r)
include run

theorem stocked (src : Original v d x n y) :
    Stock v d x (n+afterPost (bench p s)) y := by
  have p₀ := ReadBack.firstJobs run
  have p₁ := stageJobs run
  have start := initialSteps h reads md cd room p₀ le_rfl
  have act := bypass h reads md cd room p₁
  have after := stageResult h reads md cd room p₁
  rw [Nat.add_assoc n] at act after
  constructor
  · intro a
    have c := Recover.space (s:=s) a.2
    have b := away a.1
    have l : Live.home a.1 < 29 := by rw [whereAt];unfold Slot.arg;have := ordinal a.1;omega
    exact (act.lanes _ l b _ c).trans ((decoding h reads md cd room p₀ a.1 c).trans (src.sources a))
  intro j q e
  exact (after.2 q j (ReadBack.offer e)).trans ((start.pieces q).trans (src.pieces q))

theorem readyResult (src : Original v d x n y) (e : r < 3) (j : Box s.next) :
    tray v d x (n+afterRead (bench p s)) resultSlot (baseAt j) = selectedWord v y j := by
  have final := allWritten (bankJobs run) h reads md cd room (stocked h reads md cd room run src) j
  rw [Nat.add_assoc n] at final
  exact ((throughRead h reads md cd room run e).lanes _ (by decide) (.inr rfl) _ (Recover.space j)).trans final

theorem untouched (e : r < 3) : HeldOn v d x n (n+afterRead (bench p s)) resident := by
  have a := initialSteps h reads md cd room (ReadBack.firstJobs run) le_rfl
  have b := bypass h reads md cd room (stageJobs run)
  rw [Nat.add_assoc n] at b
  have c := keepSweep run h reads md cd room
  have d := throughRead h reads md cd room run e
  exact ((a.next (b.limit (fun _ _ w => .inl w))).next
    (c.limit (fun _ _ w => .inl ((small w).trans (by decide))))).next
      (d.limit (fun _ _ w => .inl (.inl w)))


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
