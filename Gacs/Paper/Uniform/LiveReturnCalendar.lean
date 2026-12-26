module

public import Gacs.Paper.Uniform.LiveReturnPass

/-! §19.11. Place all three checks, commit and reload on
the funded schedule after the complete packet-repair phase. -/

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

def endPass (u : Visit) := 3*u.passCost
def commitAt (u : Visit) := endPass u + u.gap
def resumeAt (u : Visit) := commitAt u + u.s.Q
def restoreAt (u : Visit) := resumeAt u + u.gap
def afterRestore (u : Visit) := restoreAt u + 60*u.s.Q

def stageAt (s : Level) (p : Plan) (r : ℕ) := done s p + r*(bench p s).passCost
def agenda (v : Literal p m) (y : Wave.Triple s) : TableAt :=
  fun i => (visitAt p s i).after (targetOrder v y)

theorem stageZero : stageAt s p 0 = done s p := by rw [stageAt,Nat.zero_mul,Nat.add_zero]
theorem stageStep : stageAt s p (r+1) = stageAt s p r + (bench p s).passCost := by
  rw [stageAt,stageAt,Nat.succ_mul,Nat.add_assoc]

theorem actual (i : ℤ) (t : ℕ) :
    issuedAt v y i (done s p+t) = agenda v y i t := by
  have eq : done s p+t-s.next.process = (visitAt p s i).refreshCost+t := by
    rw [done,Nat.add_assoc,Nat.add_sub_cancel_left];rfl
  rw [issuedAt,eq,workJob]
  let u := visitAt p s i
  change (if u.refreshCost+t < u.refreshCost then u.repair _ _
      else u.after _ (u.refreshCost+t-u.refreshCost)) = _
  rw [ite_eq_right (Nat.le_add_right _ _).not_gt,Nat.add_sub_cancel_left]
  rfl

theorem runJobs (fund : Funded v (task y)) :
    SpanAt v y (done s p) (afterRestore (bench p s)) (agenda v y) := by
  let u := bench p s
  have cost : s.next.process+u.total ≤ s.next.growing := u.inTime fund.ready
  have pos : 0 < u.s.Q := by have := (stages u.s).1;omega
  unfold Visit.total at cost
  have a : LocalCopy.active s.next (done s p+afterRestore (bench p s)) := by
    change s.next.process ≤ s.next.process+u.refreshCost+afterRestore u ∧
      s.next.process+u.refreshCost+afterRestore u < s.next.growing
    unfold afterRestore restoreAt resumeAt commitAt endPass; omega
  refine ⟨⟨Nat.le_add_right _ _,(Nat.le_add_right _ _).trans_lt a.2⟩,a,fun _ _ i _ => actual i _⟩

theorem selected (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ)
    (e : r < 3) (b : t < u.passCost) :
    u.after c (r*u.passCost+t) = u.pass c r t := by
  have a := Nat.mul_le_mul_right u.passCost e
  rw [Nat.succ_mul] at a
  have div : (r*u.passCost+t)/u.passCost = r := by
    rw [Nat.mul_comm,Nat.mul_add_div (positive u),Nat.div_eq_of_lt b,Nat.add_zero]
  have rem : (r*u.passCost+t)%u.passCost = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  rw [Visit.after,ite_eq_left (by omega),div,rem]

theorem paid (fund : Funded v (task y)) (e : r < 3) :
    PaidPass v y (stageAt s p r) r := by
  apply (runJobs fund).piece
  · have a := Nat.mul_le_mul_right (bench p s).passCost e
    rw [Nat.succ_mul] at a
    unfold afterRestore restoreAt resumeAt commitAt endPass; omega
  exact fun i t b => selected (visitAt p s i) (targetOrder v y) e b


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
