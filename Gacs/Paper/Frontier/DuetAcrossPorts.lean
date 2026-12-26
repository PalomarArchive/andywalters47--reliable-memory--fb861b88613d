module

public import Gacs.Paper.Frontier.DuetAcrossGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

/-- Every contact used by the decision read is an actual continuing
member, even if the edge spans Finish. -/
theorem Across.ports (row : j.Across x i (m+1) t) (z : inside j.s i (m+1))
    (on : around i m k) (ok : guard j.M j.h (Nineteen.place j.s x k) t true) :
    let read := j.inputAt (Nineteen.place j.s x k) t
    cutPorts read ∧
    ∀ r, ∃ l, around i (m+1) l ∧ read.side r = j.cell (j.h (Nineteen.place j.s x l) t) := by
  let y := Nineteen.place j.s x k
  let read := j.inputAt y t
  have here := on.weaken (Nat.le_succ _)
  have other (r : Bool) :
      ∃ l, around i (m+1) l ∧ near j.A y r = Nineteen.place j.s x l ∧
        siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t l) r := by
    cases r
    · cases k with
      | zero => have := around.inner z here;omega
      | succ k =>
        have prev : around i (m+1) k := by unfold around at *;omega
        exact ⟨k,prev,(j.pitch_next x k).2,Thirteen.swap _ _ _ (row.edge k prev here)⟩
    have next : around i (m+1) (k+1) := by unfold around at *;omega
    exact ⟨k+1,next,(j.pitch_next x k).1,row.edge k here next⟩
  have ready (r : Bool) : paired (Control.cells read) r ∧
      (read.side r).2.kind = .member ∧
      ∃ l, around i (m+1) l ∧ read.side r = j.cell (j.h (Nineteen.place j.s x l) t) := by
    obtain ⟨l,h,pos,sib⟩ := other r
    have right : member j.A (near j.A y r) t := pos.symm ▸ row.life l h
    have see : read.adjacent r ∧ read.side r = j.cell (j.h (near j.A y r) t) :=
      j.contact_on (by rw [pos];exact sib.2.2.2.1) (row.life k here) right ok
    have same := see.2.trans (congrArg (fun q => j.cell (j.h q t)) pos)
    refine ⟨⟨see.1,?_⟩,?_,l,h,same⟩
    · change siblings _ ((Control.actor (read.side r)).toCell) r
      rw [same]
      exact sib
    rw [same]
    exact row.life _ h
  exact ⟨fun r => .inr ⟨(ready r).1,(ready r).2.1⟩,fun r => (ready r).2.2⟩

/-- The existing edge-age reserve has space for 108 additional
minimum tick intervals. The Process command cannot run here. -/
theorem edgePlus (span : c ≤ splitEnd j.s b) (time : byTime j.s c t 108)
    (old : j.s.U ≤ (stateRow j.r j.h x b k).age.val + 2*j.s.Q)
    (run : MemberRun j.A (Nineteen.place j.s x k) b t) :
    edgeAge (s:=j.s) (newRange j.s-2) (stateRow j.r j.h x t k).age := by
  have fee : t ≤ b+((splitSpan j.s+1000000000008+108:ℕ):Time)*j.s.high := by
    have small : j.s.low/4 ≤ j.s.high := by
      have h := (limits j.s).2.2.2.1
      exact (div_le_self zero_le (by norm_num : (1:Time) ≤ 4)).trans h
    apply time.trans
    rw [Nat.cast_add,add_mul,←add_assoc]
    exact add_le_add span (mul_le_mul_of_nonneg_left small zero_le)
  have age := j.edge_drift run fee (k:=2*j.s.Q) (.inr old)
  change edgeAge (s:=j.s) _ (stateRow j.r j.h x t k).age at age
  have := (stages j.s).1
  unfold edgeAge newRange splitSpan at *
  omega

end
end Gacs.Paper.Frontier.Stage

