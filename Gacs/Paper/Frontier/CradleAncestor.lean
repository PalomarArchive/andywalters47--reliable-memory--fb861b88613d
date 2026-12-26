module

public import Gacs.Paper.Frontier.CradleGrant

/-! §16.3. A first physical occurrence of a colour cannot be an animation. Recover the nonmember which was converted. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

theorem ancestor : AncestorGoal := by
  intro p δ r o x v t b d funds area initial after earlier bound
  obtain ⟨i,site,rfl⟩ := spot initial.1.1
  let y := pitch r o i
  have tape := area i site
  have col := strip_scan (r:=r.r) (c:=r.c) (M:=r.M)
    rfl rfl rfl rfl r.ground tape.dry tape.old tape.span y (by simp [y])
  have clean : Locus.Column.unbroken r.A y v b := by
    by_contra hit
    have lag := tape.span.trans (add_le_add_right
      (le_self_add.trans (inside_full r.s) : reachSpan r.s ≤ attribSpan r.s) _)
    have slack := (r.protocol funds).table.budget.safeAge
      (show budgetJ r.s ≤ splitYears + 2*lossJ r.s by unfold lossJ;omega)
    obtain ⟨u,w,j,g⟩ := col.broken (r.table funds) r.orders
      (within_J lag) slack initial.1.1 hit
    have early := (lt_add_of_pos_right u (div_pos (limits r.s).2.2.1
      (by norm_num : (0:Time)<4))).trans_le (g.read.trans g.latest)
    exact initial.2 _ _ early ⟨g.parent (r.table funds) col,
      (recipient (fixed r) col g).trans initial.1.2⟩
  have l : v ≤ t := le_self_add.trans after.le
  have seen := r.see tape (x:=y) (by simp [y]) l earlier.le
  have final := r.see tape (x:=y) (by simp [y]) (l.trans earlier.le) le_rfl
  have h := initial_segment col (r.table funds) clean initial.1.1 after earlier.le
  obtain ⟨calls⟩ := h.history col after le_rfl seen tape.span
  have same := (flows (fixed r) calls).trans initial.1.2
  have fresh : (atCell r.A ⟨y,t⟩).kind ≠ .member := by
    intro m
    exact initial.2 _ _ earlier ⟨(h.current col (r.table funds) after le_rfl final seen m).1,same⟩
  have paid := price calls bound
  exact ⟨h.colony col (r.table funds) after le_rfl final,
     ⟨h.2.2 t ⟨le_rfl,earlier.le⟩,fresh,(calls.old (r.table funds) fresh initial.1.1.2).trans
      (Nat.add_le_add_left paid _)⟩,same⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

