module

public import Gacs.Paper.Frontier.ReceiptCoilLateFocus

/-! §16.4. The usable portion of either extension has no old detached clock after the two-width inward sweep. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

namespace SpanRear
variable {l h : Time} (r : SpanRear j o a b i n w k l h)
include r

theorem sweep {m d : ℕ} (now : resident j.r j.h o ⟨x,v⟩)
    (home : j.kept o k l x) (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ m)
    (span : radius j.r j.h ⟨x,v⟩ < d) (cap : m+d ≤ k)
    (start : depthTime j.s l d ≤ v) (hi : v ≤ h) : False := by
  have after : w ≤ l := le_self_add.trans r.lag
  have open' : a ≤ l := le_self_add.trans (r.late.trans after)
  have dry : j.clearBand o l b := fun z g t e u => r.body.dry z g t (open'.trans_lt e) u
  induction d generalizing x v m with
  | zero => omega
  | succ d ih =>
    rw [depth_succ] at start
    have lv : l ≤ v := le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans start)))
    have top : v ≤ b := hi.trans r.last
    have inner : ¬innerAddr j.s (headAt j.r j.h ⟨x,v⟩).addr :=
      fun inn => (r.lower (after.trans lv) top now inn).not_ge (young.trans (by omega))
    have mem : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member := by
      intro yes
      exact inner (by simpa only [Twelve.legal,yes] using j.legal_read x v)
    have no := r.lipOut home lv hi ⟨now,mem,young.trans (by omega)⟩
    obtain ⟨t,⟨ls,st⟩,y,res,loc,size,bound⟩ :=
      j.lipStep r.body.fund dry ⟨now,mem,young⟩ (lt_of_le_of_lt (by omega) r.early)
        no le_self_add top start
    have back : j.kept o k l y := by
      by_contra out
      exact inner (leaves_kept now res loc home out).1
    exact ih res back bound (by omega) (by omega) ls (st.trans hi)

theorem prior (lo : depthTime j.s l (2*j.s.Q) ≤ v) (hi : v ≤ h)
    (home : j.kept o k l x) (now : resident j.r j.h o ⟨x,v⟩) :
    (stateRow j.r j.h o w n).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val + 6*j.s.Q := by
  by_contra! bad
  have low := r.low
  exact r.sweep now home le_rfl (j.inside_radius now) (by omega) lo hi

end SpanRear

end
end Gacs.Paper.Frontier.Stage

