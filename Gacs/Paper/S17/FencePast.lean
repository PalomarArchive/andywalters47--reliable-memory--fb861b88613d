module

public import Gacs.Paper.S17.FenceBelt
public import Gacs.Paper.S17.GrantLine

/-! §17.2. Extract the last paid activation of any wrong exterior member. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- An exterior survivor at a wrong origin must have been
dead after the first reading. Its last activation is a member
receipt, since a fresh germ or extension cannot reach old age. -/
theorem received (loc : around A I K x) (out : x ∉ I) (start : c ≤ t)
    (end' : t ≤ b) (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    ∃ u v j, c+45*A.M.P.upper < v ∧
      Taken A x a t (Fifteen.baseAt A ⟨x,t⟩) u v j := by
  have col := (w.checked x loc).short end'
  have cut : ¬Column.unbroken A x a t := by
    intro alive
    obtain ⟨live,eq⟩ := col.preserved w.work.table alive w.warm start le_rfl ⟨bad.1,rfl⟩
    refine w.fresh x loc out c ⟨le_rfl,le_self_add⟩ (start.trans end') ⟨live,?_⟩
    unfold Twelve.colony
    rw [eq]
    exact bad.2
  have mem : (atCell A ⟨x,t⟩).kind = .member := by
    by_contra no
    have stock : Mature (atCell A ⟨x,t⟩) 40000 := ⟨bad.1,no,old.resolve_left no⟩
    refine cut (col.old_unbroken w.work.table w.germ (end'.trans w.short') stock ?_)
    have h := w.room
    unfold Gap15.lossJ Gap15.budgetJ
    rw [show Gap15.attribUnits=846302829 by decide]
    omega
  have bound : t ≤ a+Gap15.attribSpan s := end'.trans
    (w.short'.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))
  obtain ⟨u,v,j,h⟩ := col.broken w.work.table w.germ (Gap15.within_J bound) (by
    have q := w.work.table.budget.cover
    unfold Gap15.lossJ at q
    omega) (o:=Fifteen.baseAt A ⟨x,t⟩) ⟨rfl,mem⟩ cut
  refine ⟨u,v,j,?_,h⟩
  by_contra! soon
  have early : c+45*A.M.P.upper ≤ t := le_of_not_ge fun before =>
    w.fresh x loc out t ⟨start,before⟩ end' bad
  obtain ⟨eq,m⟩ := h.kept _ ⟨soon,early⟩
  have late := w.warm.le.trans (show c ≤ c+45*A.M.P.upper from le_self_add)
  have y : (atCell A ⟨x,c+45*A.M.P.upper⟩).kind.live := by rw [m]; trivial
  have k := w.toScan.head_ok (w.scans x loc _ ⟨le_self_add.trans late,early.trans end'⟩)
    (le_add_self.trans late) y
  have r := w.toScan.head_ok (w.scans x loc _ ⟨le_self_add.trans (late.trans early),end'⟩)
    (le_add_self.trans (late.trans early)) bad.1
  refine w.fresh x loc out _ ⟨le_self_add,le_rfl⟩ (early.trans end') ⟨y,?_⟩
  exact fun fail => bad.2 (((placed x _ r).1 mem).trans
    (eq.symm.trans (((placed x _ k).1 m).symm.trans fail)))
end Fence

end
end Gacs.Paper.Seventeen
