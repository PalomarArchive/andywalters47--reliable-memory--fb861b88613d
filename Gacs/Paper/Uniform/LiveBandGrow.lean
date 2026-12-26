module

public import Gacs.Paper.Uniform.LiveBandRestore

/-! §19.11. The display copies after Restore share one buffer. They cannot alter either branch of Pl-redun or Hold, even when a display is empty. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


theorem noPost (e : finishAt s p ≤ n) (small : k ≤ 4) :
    untouched s (issuedAt v y i n) k := by
  let l := n-done s p
  have b : afterRestore (visitAt p s i) ≤ l := by
    change afterRestore (bench p s) ≤ _
    unfold finishAt at e
    unfold l;omega
  have eq : n=done s p+l := by unfold l;unfold finishAt at e;omega
  rw [eq,ReadBack.actual]
  unfold agenda
  erw [lastAction _ _ b]
  have a (j : Bool) : k ≠ Slot.temp j ∧ Slot.temp j < 30 := by
    cases j <;> unfold Slot.temp <;> simp <;> omega
  unfold Visit.displays
  split
  · exact Bands.outward _ _ _ _ _ _ (a _).2 (a _).1 (by omega)
  exact Bands.idle _ _

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem onView (l : k ≤ 4) : Stays v d x (finishAt s p) s.next.growing k := by
  have b := ReadBack.budget reads.cost
  suffices ∀ t, finishAt s p ≤ t → t ≤ s.next.growing →
      Stays v d x (finishAt s p) t k from this _ b.2.le le_rfl
  intro t lo hi
  induction t,lo using Nat.le_induction with
  | base => exact same _ _ _ _ _
  | succ t lo ih =>
    apply (ih (by omega)).next
    intro i a j
    exact keeps h reads md cd room (by omega) ⟨b.1.trans lo,hi⟩
      (fun _ _ => noPost lo l) a j (by unfold date;omega) le_rfl

theorem toHold : Stays v d x (resume s p) s.next.growing Slot.hold :=
  (reserved h reads md cd room).next (onView h reads md cd room (by decide))

omit cd in
theorem toGrow (setup : p.setup = 305) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program) (q : Piece s.next) :
    Placed v d x s.next.growing q ok (Repair.field v d x (finishAt s p) q) := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have a := Bands.post h reads md room setup ok codec q
  unfold Complete at a
  exact a.keep (onView h reads md cd room (by decide))


end
end Gacs.Paper.Uniform.Live.Parity.Bands

