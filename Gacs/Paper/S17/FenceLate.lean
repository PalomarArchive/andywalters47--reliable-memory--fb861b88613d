module

public import Gacs.Paper.S17.FenceIssuer

/-! §17.2. All late alien stock must have survived in place throughout the warm suffix. -/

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

/-- The complete column can be restricted to a later start
without extending any spatial or temporal guard. -/
theorem tail (loc : x ∈ I) (atTime : a ≤ u) (last : t ≤ b) :
    Locus.Column A x u t := by
  have col := w.checked x ⟨x,loc,by simp; positivity⟩
  exact ⟨col.ground,col.width,col.low,col.high,col.ready.trans atTime,
    fun _ h r => col.check _ ⟨atTime.trans_lt h.1,h.2.trans last⟩ r,
    fun j _ h => col.other j _ ⟨atTime.trans h.1,h.2.trans last⟩⟩

/-- Any young grant after the initial 44 warm dwells is
aligned. A new germ or extension cannot be mature. Therefore
a stray mature reading requires the same unbroken lifetime. -/
theorem held (guard : pass A I o K a c b) (loc : x ∈ I)
    (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    Column.unbroken A x (c+44*A.M.P.upper) t := by
  let r := c+44*A.M.P.upper
  have begin₀ : a ≤ r := le_self_add.trans (w.warm.le.trans le_self_add)
  have col := w.tail loc begin₀ end'
  have limit : t ≤ r+reachSpan s := end'.trans (w.short'.trans (add_le_add_left begin₀ _))
  by_cases m : (atCell A ⟨x,t⟩).kind = .member
  · by_contra lost
    obtain ⟨u,v,j,h⟩ := col.broken w.work.table w.germ (Gap15.within_J
      (limit.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))) (by
        have q := w.work.table.budget.cover
        unfold Gap15.lossJ at q
        omega) (o:=Fifteen.baseAt A ⟨x,t⟩) ⟨rfl,m⟩ lost
    have parent := h.parent w.work.table col
    have offered := (h.grant.issued (h.kept v ⟨le_rfl,h.latest⟩).2 w.work.heal).2.2.2.1
    have date := h.prior.le.trans (h.latest.trans end')
    have eq := w.issuer_at guard loc h.first.le date parent.2 offered
    have early := w.warm.le.trans (le_self_add.trans enough)
    have legal := w.toScan.head_ok (w.surveyed loc early end') (le_add_self.trans early) bad.1
    exact bad.2 (((placed x _ legal).1 m).trans (parent.1.symm.trans eq))
  have stock : Mature (atCell A ⟨x,t⟩) 40000 := ⟨bad.1,m,old.resolve_left m⟩
  refine col.old_unbroken w.work.table w.germ limit stock ?_
  have h := w.room
  unfold Gap15.lossJ Gap15.budgetJ
  rw [show Gap15.attribUnits=846302829 by decide]
  omega
end Fence

end
end Gacs.Paper.Seventeen
