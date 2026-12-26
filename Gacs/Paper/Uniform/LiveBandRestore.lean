module

public import Gacs.Paper.Uniform.LiveBandReturn

/-! §19.11. The physical reverse spread installs the packet checks on both branches while leaving the committed Hold intact. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem reserved : Stays v d x (resume s p) (finishAt s p) Slot.hold := by
  have run := runRestore reads.cost
  rw [endTime]
  apply (waited h reads md cd room (by decide : Slot.hold < 30)).next
  cases f : (targetOrder v y).fromMail with
  | none =>
    rw [f] at run
    exact empty h reads md cd room (by decide) run
  | some pair =>
    obtain ⟨z,j⟩ := pair
    rw [f] at run
    have g : Fits s.next z.val Slot.updated 0 :=
      ⟨z.isLt,by decide,by decide,(Repair.fitsAt _).1⟩
    exact protectedSlot h reads md cd room g run (by decide) (by decide)

omit cd in
theorem post (setup : p.setup = 305) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program) (q : Piece s.next) :
    Complete v d x (finishAt s p) ok q := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have savedWord := afterRepair h reads md room setup ok codec q
  unfold Complete at savedWord
  have old := savedWord.keep (saved h reads md cd room)
  have run := runRestore reads.cost
  rw [Complete,restored h reads md cd room,endTime]
  unfold readValue
  cases f : (targetOrder v y).fromMail with
  | none =>
    rw [f] at run
    exact old.keep (empty h reads md cd room (by decide) run)
  | some pair =>
    obtain ⟨z,j⟩ := pair
    rw [f] at run
    have g : Fits s.next z.val Slot.updated 0 :=
      ⟨z.isLt,by decide,by decide,(Repair.fitsAt _).1⟩
    by_cases eq : q = z
    · subst q
      simp only [ite_true]
      exact loaded h reads md cd room g run z rfl (received h reads md setup room ok codec f)
    simp only [ite_eq_right eq]
    exact leftOut h reads md cd room g run q (fun a => eq (Fin.ext a)) old


end
end Gacs.Paper.Uniform.Live.Parity.Bands

