module

public import Gacs.Paper.Uniform.LiveReturnChecks

/-! §19.11. The two final votes share a call and operate on
separate destinations. Restore starts only after both gap charges. -/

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

def commitRow (on : Bool) := fun k =>
  if on ∧ k = Slot.updated then voteAct 19 else Repair.modify Slot.hold (voteAct 5) k

variable (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ)

theorem commitActs : installs (u.commit c) (commitRow c.fromMail.isSome) := by
  refine ⟨rfl,fun o a b => ?_⟩
  let z := o.majority Slot.hold 5 6 7
  have e : ∀ k, Mail.code o k false = Mail.idle →
      Mail.code z k false = (none,Repair.modify Slot.hold (voteAct 5) k) :=
    (installs_vote Slot.hold 5).2 o a b |>.2.2
  cases tag : c.fromMail.isSome with
  | false =>
    have eq : u.commit c = tally Slot.hold 5 := by simp only [Visit.commit,tag,Bool.false_eq_true,↓reduceIte];rfl
    rw [eq]
    exact ⟨a,b,e⟩
  | true =>
    have eq : (u.commit c).assign o = z.majority Slot.updated 19 20 21 := by
      simp only [Visit.commit,tag,ite_true];rfl
    rw [eq]
    refine ⟨a,b,fun k g => ?_⟩
    change Mail.code (z.majority Slot.updated 19 20 21) k false = _
    by_cases p : k = Slot.updated
    · subst k
      have first : Mail.code z Slot.updated false = Mail.idle := e _ g
      exact ((installs_vote Slot.updated 19).2 z a b).2.2 Slot.updated first
    simp only [Mail.code,Orders.majority,Orders.act,Mail.equality,p,false_and,ite_false,
      commitRow,and_false]
    exact e k g

theorem waiting (b : t < u.gap) : u.after c (endPass u+t) = blank := by
  unfold Visit.after endPass
  dsimp only
  split_ifs <;> first | omega | rfl

theorem atCommit (b : t < u.s.Q) : u.after c (commitAt u+t) = u.commit c := by
  unfold Visit.after commitAt endPass
  dsimp only
  split_ifs <;> first | omega | rfl

theorem resting (b : t < u.gap) : u.after c (resumeAt u+t) = blank := by
  unfold Visit.after resumeAt commitAt endPass
  dsimp only
  split_ifs <;> first | omega | rfl

theorem atRestore (b : t < 60*u.s.Q) : u.after c (restoreAt u+t) = u.restore c t := by
  unfold Visit.after restoreAt resumeAt commitAt endPass
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)

variable (paid : Funded v (task y))
include paid

theorem preCommit :
    Series v y (stageAt s p 3) (bench p s).gap (fun _ => Act.keep) := by
  apply (runJobs paid).segment
  · unfold afterRestore restoreAt resumeAt commitAt endPass;omega
  intro i t b
  unfold agenda
  erw [waiting (visitAt p s i) (targetOrder v y) b]
  exact installs_idle

theorem committing :
    Series v y (done s p+commitAt (bench p s)) s.next.Q
      (commitRow (targetOrder v y).fromMail.isSome) := by
  apply (runJobs paid).segment _ (bench p s).s.Q
  · unfold afterRestore restoreAt resumeAt;omega
  intro i t b
  have e := atCommit (visitAt p s i) (targetOrder v y) b
  unfold agenda
  erw [e]
  exact commitActs (visitAt p s i) (targetOrder v y)

theorem postCommit :
    Series v y (done s p+resumeAt (bench p s)) (bench p s).gap (fun _ => Act.keep) := by
  apply (runJobs paid).segment
  · unfold afterRestore restoreAt;omega
  intro i t b
  unfold agenda
  erw [resting (visitAt p s i) (targetOrder v y) b]
  exact installs_idle


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
