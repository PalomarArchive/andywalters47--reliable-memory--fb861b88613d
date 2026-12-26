module

public import Gacs.Paper.Frontier.CurtainOlder

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

/-- A continuous covered member retains the address from its dry row,
even when the rest of that row has disappeared. -/
theorem atPitch (ok : Gap15.funded j.s)
    (h : carries e k a t) (first : members j.r j.h e.y a)
    (on : k < j.s.Q) (date : u ∈ Set.Icc a t) :
    (j.cell (j.h (point j e.y k) u)).2.core.val.addr.val = k := by
  let r := h.1.during le_rfl date.1 date.2
  let y := (stateRow j.r j.h e.y u k).toHead
  have g : Twelve.legal y := (j.cell (j.h (point j e.y k) u)).2.core.property
  have l := (inner_iff 0 y).mp ((Twelve.placed 0 y g).1 (r.live u ⟨date.1,le_rfl⟩))
  have n : Twelve.index y = (k:ℤ) :=
    (r.fixed (j.table ok)).trans (first.1.2 k on)
  exact (Int.emod_eq_of_lt l.1 l.2).symm.trans n

theorem clock (h : carries e k a t) (low : j.pinTime a Twelve.reach ≤ u) (order : u ≤ v)
    (last : v ≤ t) : heightAt j e.y k u ≤ heightAt j e.y k v :=
  j.curtainOlder (h.1.during (le_self_add.trans low) order last)
    (fun _ d => h.2.2 _ ⟨low.trans d.1,d.2.trans_le last⟩)
    (fun _ d => h.2.1 _ ⟨(le_self_add.trans low).trans d.1,d.2.trans_le last⟩)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

