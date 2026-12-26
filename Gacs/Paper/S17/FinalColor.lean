module

public import Gacs.Paper.S17.FinalLate
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Match the opposing tips by the original row on both sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
variable {r : Rims j.s} {u : Time} {n : ℕ}

/-- Color agrees along any uninterrupted piece of a member row. -/
theorem linked_hue (le : m ≤ n) (h : ∀ l, m ≤ l → l < n → joint j.A x u l) :
    (Seventeen.row j.A x u m).color = (Seventeen.row j.A x u n).color := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n low ih =>
    exact (ih fun l ll lh => h _ ll (Nat.lt_succ_of_lt lh)).trans
      (link_facts _ _ _ (h n low (Nat.lt_succ_self n))).2.1

end Chain
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s} {u w z : Time}
include q

/-- A survivor on a flank has retained precisely its physical color. -/
theorem fixed_hue (shape : e.Rising r v b) (seen : e.planted r a z)
    (fl : flank (j:=j) r k) (date : w ∈ Set.Icc a z) (stop : z ≤ e.v) :
    (Seventeen.row j.A e.y w k).color = (Seventeen.row j.A e.y a k).color := by
  let y := Nineteen.place j.s e.y k
  have run := q.standing shape.cover fl ⟨date.1,date.2.trans stop⟩
    (fun n g t h => seen n g t ⟨h.1,h.2.trans date.2⟩)
  obtain ⟨p⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have bit := j.earlier_bit p run j.retained (n:=p.n) le_rfl
  rw [p.last] at bit
  exact bit

/-- Only the timing test can fail between the two actual tips.
Their addresses and colors already agree. -/
theorem matched (shape : e.Rising r v b) (seen : e.planted r a z)
    (after : a ≤ t) (stop : z ≤ e.v)
    (div : Chain.Divided j e.y r t u z k) (date : w ∈ Set.Icc t z) :
    Matched (Seventeen.row j.A e.y w k) (Seventeen.row j.A e.y w (k+1)) true := by
  have L := shape.L
  have R := shape.R
  have l := div.left
  have h := div.right
  have qq := div.space
  have p := div.row _ date k (by omega)
  have p' := div.row _ date (k+1) qq
  refine ⟨j.registered p.1,j.registered p'.1,?_,?_⟩
  · change (j.A.F (j.h (Seventeen.baseAt j.A e.y (k+1)) w)).addr.val =
      (j.A.F (j.h (Seventeen.baseAt j.A e.y k) w)).addr.val + 1
    rw [p.2,p'.2];omega
  have real := show w ∈ Set.Icc a z from ⟨after.trans date.1,date.2⟩
  have old := (q.land.base a ⟨le_rfl,le_self_add.trans q.land.near.le⟩).1.1.1.2
  have ll := q.fixed_hue shape seen (k:=0) (by unfold flank; omega) real stop
  have rr := q.fixed_hue shape seen (k:=r.R) (by unfold flank; omega) real stop
  refine Eq.trans (Chain.linked_hue (j:=j) (m:=0) (Nat.zero_le k) ?_).symm ?_
  · exact fun n _ n₁ => div.linked w date n (by omega) (by omega)
  refine ll.trans ((Chain.linked_hue (j:=j) (m:=0) (n:=r.R) (Nat.zero_le _) ?_).trans
    (rr.symm.trans (Chain.linked_hue (j:=j) h ?_).symm))
  · exact fun n _ n₁ => old n (by change n+1 < j.s.Q; omega)
  · exact fun n n₀ n₁ => div.linked w date n (by omega) (by omega)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
