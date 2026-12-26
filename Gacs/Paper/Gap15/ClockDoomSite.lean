module

public import Gacs.Paper.Gap15.ClockDoomCall
public import Gacs.Paper.S17.PriceAnimation

/-! G · §16.4 → §20.2. Column consequences of one threatened return. Every member later occupying its original position either lived throughout or received at least one real grant from a member of this very colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom


open Seventeen.Locus
variable {j}

def closedRow (j : Stage p e) (o : ℤ) (c : Config ℤ j.L.S) :=
  ∀ x, Twelve.origin x (j.r.state (c x)).toHead = o → (j.r.state (c x)).kind = .member →
    shut (j.r.state (c x))

theorem aligned (h : belonging j.A o x t) : ∃ k < j.s.Q, x = Nineteen.place j.s o k := by
  have m : (headAt j.r j.h ⟨x,t⟩).kind = .member := h.2
  refine j.in_pitch ⟨by rw [m];trivial,by rw [m];decide,?_⟩ m
  have a : x - (headAt j.r j.h ⟨x,t⟩).addr.val*j.s.B = o := h.1
  exact sub_eq_iff_eq_add.mp a

theorem own (row : members j.r j.h o a) (on : k < j.s.Q) :
    belonging j.A o (Nineteen.place j.s o k) a := by
  have d := (j.row_resident row on).2.2
  exact ⟨sub_eq_iff_eq_add.mpr d,(row.2.2 k on).2⟩

theorem stays (f : Gap15.funded j.s) (col : Locus.Column j.A x a t)
    (now : belonging j.A o x t) (budget : byTime j.s a t n)
    (slack : stopAt j.s + n < j.s.U-1)
    (past : ∀ u ∈ Set.Ico a t, closedRow j o (atTime j.h u)) :
    Locus.Column.unbroken j.A x a t := by
  by_contra absent
  obtain ⟨u,v,r,found⟩ := col.broken (j.table f) j.orders budget slack now absent
  have issued := (found.grant.issued (found.kept _ ⟨le_rfl,found.latest⟩).2
    (j.protocol f).heal).2.2.1
  have donor := found.parent (j.table f) col
  have delay : 0 < j.s.low/4 := by have := (limits j.s).2.2.1;positivity
  have date := (lt_add_of_pos_right u delay).trans_le (found.read.trans found.latest)
  have blocked := past u ⟨found.first.le,date⟩ _ donor.1 donor.2
  exact issued.2.2.2.2.2.1 ⟨blocked.2.1,blocked.1⟩

end Doom


end Stage

end
end Gacs.Paper.Frontier
