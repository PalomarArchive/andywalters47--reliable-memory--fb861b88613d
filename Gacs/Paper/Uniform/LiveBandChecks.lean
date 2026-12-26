module

public import Gacs.Paper.Uniform.LiveBandBallot

/-! §19.11. The actual re-encoder and staggered voter put the correct opposite-half checks on the selected output shelf, at the same offset as the low packet on either branch. -/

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
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (room : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup room ok codec

theorem allThree (q : Piece s.next) (l : ℕ) (small : l ≤ 3) :
    let u := updateMode y
    let n := reserveAt s p q.val
    ∀ j < l, Coded v d x (votes (bench p s) n l u) (firstSlot s.next u) (Slot.check j)
      ok (tray v d x (n+60*s.next.Q) (firstTarget u) (firstSlot s.next u)) := by
  intro u n
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have run := Repair.work reads.cost q.isLt
  induction l with
  | zero => intro j e;omega
  | succ l ih =>
    let t := votes (bench p s) n l u
    have eq : votes (bench p s) n (l+1) u = t+(bench p s).runSlice u := by
      unfold t votes;rw [Nat.succ_mul l,← Nat.add_assoc]
    intro j e
    by_cases active : j = l
    · subst j
      have low := (Repair.three run h reads md cd room _ small).2 l e
      change tray v d x (votes (bench p s) n (l+1) u) (Slot.check l) (firstSlot s.next u) = _ at low
      rw [eq] at low ⊢
      exact known room (by unfold Slot.check;omega)
        (Pulse.BusRun.every h reads md setup room ok codec q ⟨l,small⟩) low
    rw [eq]
    exact (ih (by omega) j (by omega)).keep (holds h reads md cd room
      (by unfold Slot.check;omega) (passAt run l small)
      (fun i t _ => sliceFree s (visitAt p s i) u l (.inr ⟨j,by omega,rfl⟩) small t))
      (firstFits s.next u).endAt

theorem voted (q : Piece s.next) :
    let u := updateMode y
    let n := reserveAt s p q.val
    Coded v d x (n+backAt (bench p s) u) (firstSlot s.next u) (votedSlot u)
      ok (tray v d x (n+60*s.next.Q) (firstTarget u) (firstSlot s.next u)) := by
  intro u n
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have run := Repair.work reads.cost q.isLt
  have eq : votes (bench p s) n 3 u = n+voteAt (bench p s) u := by
    rw [votes,voteAt,Nat.add_assoc]
  have old := allThree h reads md setup room ok codec q 3 le_rfl
  change ∀ j < 3, Coded v d x (votes (bench p s) n 3 u) _ _ ok _ at old
  rw [eq] at old
  have l (u : Bool) : votedSlot u < 19 ∨ 19+2 < votedSlot u := by cases u <;> decide
  have b (u : Bool) : votedSlot u < 30 := by cases u <;> decide
  rw [backAt,← Nat.add_assoc]
  exact Bands.tally h reads md cd room (voting run) (fun _ _ _ => rfl)
    (show 0 < s.next.Q by have := (stages s.next).1;omega) (tallyAt s (l u)) (b u) (by decide)
    (firstFits s.next u).endAt old


end
end Gacs.Paper.Uniform.Live.Parity.Bands

