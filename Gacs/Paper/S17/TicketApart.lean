module

public import Gacs.Paper.S17.MarchTicket
public import Gacs.Paper.S17.MarkTrace

/-! §16.4 → §20.2. Separate actual cold writes by charging the surviving member counter across the observed switches. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Control
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A surviving switch loses at most one count of its old
March timer. This includes marked moves and both cut cases. -/
theorem timer_spent {i : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Control.Follows i z) (l : i.center.2.kind.live) (m : z.kind.live) :
    i.center.2.marchWait.val ≤ z.marchWait.val+1 := by
  have live : Control.continuing i (Control.change i) := ⟨l,h.kind ▸ m⟩
  obtain ⟨w,rfl⟩ := h.on m.1
  rw [put_march]
  change i.center.2.marchWait.val ≤ (if Control.continuing i (Control.change i) then
      if Control.ending i then loaded p₁ else Control.marchClock i else Control.startMarch (Control.change i).kind).val+1
  rw [ite_eq_left live]
  split
  · exact (Nat.le_of_lt_succ i.center.2.marchWait.isLt).trans (Nat.le_succ _)
  exact Control.march_spent i

/-- A 42-upper-dwell interval cannot contain two ordinary
changes on the same continuously active column. The physical
separation of writes pays even for clipped end dwells. -/
theorem apart_tickets (r : MemberRun j.A x a b)
    (first : j.ticket x a) (last : j.ticket x b) (ordered : a < b) :
    a+42*j.M.P.upper ≤ b := by
  obtain ⟨w,h,now⟩ := last.2.2
  let z := max a w
  have zb : z < b := max_lt ordered h
  have run := r.during (le_rfl : a ≤ a) (show a ≤ z from le_max_left _ _) zb.le
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cost : (j.countAt x a).val ≤ (j.countAt x z).val+g.n :=
    j.spent_run run g (fun y => y.marchWait.val) timer_spent
  rw [first.2.1,now z ⟨le_max_right _ _,zb⟩] at cost
  have k : 63+1 < g.n := by norm_num [loaded,p₁,p₀] at cost; omega
  have low : 42*j.M.P.upper ≤ (↑(63:ℕ):Time)*j.M.P.lower := by
    have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] at ratio ⊢
    norm_num
    linarith
  exact (add_le_add_right low _).trans ((interior_toll g run 63 k).trans
    ((g.point k.le).2.1.trans zb.le))

end Stage

end
end Gacs.Paper.Frontier
