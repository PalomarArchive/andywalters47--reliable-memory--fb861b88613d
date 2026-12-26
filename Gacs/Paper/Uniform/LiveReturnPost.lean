module

public import Gacs.Paper.Uniform.LiveReturnParts

/-! §§18.5,19.11. First local post. The addressed old payload
is unloaded, spread and decoded in the proper tray. The home
argument is untouched even for a simultaneous second command. -/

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
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

def keptAtPost (k : ℕ) := retained k ∨ k = Slot.arg 1

theorem stageResult (run : SpanAt v y n (posting (bench p s)) (issuePost v y)) :
    HeldOn v d x n (n+posting (bench p s)) keptAtPost ∧
    ∀ q j, (targetOrder v y).toMail = some (q,j) →
      tray v d x (n+posting (bench p s)) postSlot 0 = Repair.field v d x n q := by
  cases e : (targetOrder v y).toMail with
  | none =>
    refine ⟨safeOn h reads md cd room run ?_,fun _ _ z => by cases z⟩
    intro i t _
    unfold issuePost Visit.stage
    erw [e]
    exact vacated _ _
  | some z =>
    obtain ⟨q,j⟩ := z
    let u := bench p s
    have lo : Interval v y n (60*s.next.Q)
        (fun t => spread s.next q.val Slot.refresh 0 t false) := by
      have r := run.start (60*u.s.Q) _ (by unfold posting;change 60*u.s.Q ≤ 60*u.s.Q+_;omega)
        (fun _ _ _ => rfl)
      apply r.leg
      intro i t b
      unfold issuePost Visit.stage
      erw [e]
      exact ite_eq_left (show t < 60*(visitAt p s i).s.Q from b)
    have hi : Series v y (n+60*s.next.Q) (2*u.code)
        (Repair.modify postSlot (copyAct Slot.refresh)) := by
      apply run.segment _ _ (le_refl _)
      intro i t _
      unfold issuePost Visit.stage
      erw [e]
      simp only [ite_eq_right (show ¬(60*(bench p s).s.Q+t < 60*(visitAt p s i).s.Q)
        from (Nat.le_add_right (60*s.next.Q) t).not_gt)]
      exact installs_copy _ true Slot.refresh postSlot 0 _ (by decide)
    have z := (fitsAt s.next).1
    have a := packOut h reads md cd room (show Fits s.next q.val Slot.refresh 0 from
      ⟨q.isLt,by decide,by decide,z⟩) lo
    have b := rails h reads md cd room hi (ok:=keptAtPost) (by
      intro k _ val
      unfold keptAtPost retained Slot.util Slot.arg at val
      exact ite_eq_right (show k ≠ postSlot by unfold postSlot Slot.plUpdate;omega))
    have cost : n+posting (bench p s) = n+60*s.next.Q+2*u.code := (Nat.add_assoc _ _ _).symm
    rw [cost]
    refine ⟨(a.1.limit ?_).next b,?_⟩
    · unfold keptAtPost retained Slot.util Slot.arg Slot.refresh;intros;omega
    intro f l word
    have fq : q=f := (Prod.mk.inj (Option.some.inj word)).1
    subst f
    exact (recode h reads md cd room hi (by have := lengthCode u; omega)
      (k:=postSlot) (by decide) (a:=Slot.refresh) (by decide) z rfl rfl
      (immediate (off:=60*s.next.Q) run (le_refl _) (by have := lengthCode u;omega) (by
        intro i t g
        unfold issuePost Visit.stage
        erw [e]
        simp only [ite_eq_right (show ¬(60*s.next.Q+t < 60*(visitAt p s i).s.Q)
          from (Nat.le_add_right (60*s.next.Q) t).not_gt)]
        unfold Visit.payload
        exact Repair.decode cd rfl _ _))).trans a.2


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
