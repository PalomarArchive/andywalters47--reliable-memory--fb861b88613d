module

public import Gacs.Paper.Uniform.LiveReturnSource

/-! §19.11. Read-back routes one actual low strip, from either
source, without disturbing a prior candidate. Both possible
placements fit, including the last drawer. -/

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

def other (r k : ℕ) := retained k ∧ k ≠ Slot.check r

theorem inputFits (j : Box s.next) {w ℓ : ℕ} (c : Command s.next w ℓ) :
    let b := inputForPacket c j
    FromTo s.next b.1 readSlot b.2 0 := by
  unfold inputForPacket
  split
  · exact ⟨by decide,by decide,by decide,(Repair.fitsAt _).1,(Repair.fitsAt _).1⟩
  exact ⟨show Slot.arg 1 < 29 by decide,by decide,show Slot.arg 1 ≠ readSlot by decide,Recover.space j,(Repair.fitsAt _).1⟩

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem readResult (e : r < 3)
    (run : SpanAt v y n (fetching (bench p s)) (issueRead v y r)) :
    HeldOn v d x n (n+fetching (bench p s)) (other r) ∧
    ∀ q j, (targetOrder v y).fromMail = some (q,j) →
      tray v d x (n+fetching (bench p s)) (Slot.check r) 0 = reaching v y d x n j := by
  cases eq : (targetOrder v y).fromMail with
  | none =>
    refine ⟨safeOn h reads md cd room run ?_,fun _ _ z => by cases z⟩
    intro i t _
    unfold issueRead Visit.readBack
    erw [eq]
    exact vacated _ _
  | some pair =>
    obtain ⟨q,j⟩ := pair
    let u := bench p s
    let src := inputForPacket (targetOrder v y) j
    have lo : Interval v y n (20*s.next.Q)
        ((cross s.next src.1 readSlot src.2 0 false).run s.next) := by
      have leg := run.start (20*u.s.Q) _ (by unfold fetching; change 20*u.s.Q ≤ 20*u.s.Q + _; omega)
        (fun _ _ _ => rfl)
      apply leg.leg
      intro i t b
      unfold issueRead Visit.readBack
      erw [eq]
      exact ite_eq_left (show t < 20*(visitAt p s i).s.Q from b)
    have hi : Series v y (n+20*s.next.Q) (2*u.code)
        (Repair.modify (Slot.check r) (copyAct readSlot)) := by
      apply run.segment _ _ (le_refl _)
      intro i t _
      unfold issueRead Visit.readBack
      erw [eq]
      simp only [ite_eq_right (show ¬(20*(bench p s).s.Q+t < 20*(visitAt p s i).s.Q)
        from (Nat.le_add_right (20*s.next.Q) t).not_gt)]
      exact installs_copy _ false readSlot (Slot.check r) 0 _ (by unfold Slot.check;omega)
    have span := inputFits j (targetOrder v y)
    have move := movedLow h reads md cd room span lo
    have a := movedRest h reads md cd room span lo
    have b := rails h reads md cd room hi (ok:=other r) (fun _ _ val => ite_eq_right val.2)
    have cost : n+fetching (bench p s) = n+20*s.next.Q+2*u.code := (Nat.add_assoc _ _ _).symm
    rw [cost]
    refine ⟨(a.limit ?_).next b,?_⟩
    · unfold other retained Slot.util readSlot Slot.plUpdate;intros;omega
    intro f l word
    have fq : j=l := (Prod.mk.inj (Option.some.inj word)).2
    subst l
    have disjoint : readSlot ≠ Slot.check r := by unfold readSlot Slot.plUpdate Slot.check;omega
    refine (eitherPayload (src:=readSlot) (dst:=Slot.check r) (A:=0)
      h reads md room run (off:=20*s.next.Q) (le_refl _) ?_ (Nat.zero_le _) (by decide)
      (by unfold Slot.check;omega) disjoint cd (Repair.fitsAt _).1
      (by have := lengthCode (visitAt p s 0);omega)).trans move
    intro i t _
    unfold issueRead Visit.readBack
    erw [eq]
    simp only [ite_eq_right (show ¬(20*s.next.Q+t < 20*(visitAt p s i).s.Q)
      from (Nat.le_add_right (20*s.next.Q) t).not_gt)]
    change (visitAt p s i).payload false _ _ (20*s.next.Q+t-20*s.next.Q) = _
    rw [Nat.add_sub_cancel_left]
    rfl


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
