module

public import Gacs.Paper.Uniform.LiveReturnMajority

/-! §19.11. The actual reverse spread writes only the addressed
packet. If there is no read-back, this whole interval is idle. -/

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

theorem endTime : finishAt s p = loading s p+60*s.next.Q := (Nat.add_assoc _ _ _).symm

theorem runRestore (fund : Funded v (task y)) :
    Interval v y (loading s p) (60*s.next.Q) (fun t =>
      match (targetOrder v y).fromMail with
      | none => none
      | some (q,_) => spread s.next q.val Slot.updated 0 t true) := by
  apply (runJobs fund).legSegment (restoreAt (bench p s)) (60*(bench p s).s.Q) le_rfl
  intro i t b
  have w := atRestore (visitAt p s i) (targetOrder v y) b
  change (visitAt p s i).after (targetOrder v y) (restoreAt (visitAt p s i)+t) = _
  rw [w]
  unfold Visit.restore
  cases (targetOrder v y).fromMail <;> rfl

def readValue (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ) (q : Piece s.next) :=
  match (targetOrder v y).fromMail with
  | some (z,j) =>
    if q = z then onWire v y d x (done s p) j else Repair.field v d x (done s p) q
  | none => Repair.field v d x (done s p) q

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem restored (q : Piece s.next) :
    Repair.field v d x (finishAt s p) q = readValue v y d x q := by
  have r := runRestore reads.cost
  have prior := atLoad h reads md cd room
  rw [endTime]
  unfold readValue
  cases f : (targetOrder v y).fromMail with
  | none =>
    rw [f] at r
    exact ((heldIdle h reads md cd room r).pieces q).trans (prior.1.pieces q)
  | some pair =>
    obtain ⟨z,j⟩ := pair
    rw [f] at r
    have g : Fits s.next z.val Slot.updated 0 :=
      ⟨z.isLt,by decide,by decide,(Repair.fitsAt _).1⟩
    by_cases eq : q = z
    · subst q
      simp only [ite_true]
      have entry := prior.2 z j f
      rw [tray_eq _ _ _ _ _ g.upper room] at entry
      exact (loadPacket h reads md cd.inner room g r).trans entry
    simp only [ite_eq_right eq]
    exact (restPacket h reads md cd room g r q (fun _ a => eq (Fin.ext a))).trans (prior.1.pieces q)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
