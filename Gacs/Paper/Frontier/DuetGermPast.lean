module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetThroughCompute

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}


def axis (j : MachineStage g) (o : ℤ) := o+center j.s*j.s.B

/-- The protected area covers an internal germ and even the immediate
donor one pitch past its end. No guard on the surrounding colonies. -/
theorem dryGuard (dry : Dry (g:=g) j o t) (last : v ≤ t) {i : Address j.s}
    (near : -1 ≤ i.val ∧ i.val ≤ j.s.Q) :
    Fourteen.guard j.M j.h (Pressure.body j (axis j o) i.val) v true := by
  let m := min i.val.toNat (j.s.Q-1)
  have Q := (stages j.s).1
  have inside : m < j.s.Q := by unfold m;omega
  have delta : |Pressure.body j (axis j o) i.val - Nineteen.place j.s o m| ≤ (j.s.B:ℤ) := by
    rw [Pressure.body,axis,Nineteen.place,show o + center j.s * j.s.B + (i.val-center j.s)*j.s.B -
      (o+(m:ℤ)*j.s.B) = (i.val-m)*j.s.B by ring, abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_of_le_one_left (Int.natCast_nonneg _) (by rw [abs_le]; unfold m;omega)
  apply Fourteen.cover
  rintro u past cost ⟨z,band,hurt⟩
  have width : 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 210 ≤ j.s.Q from Q)
  have dist : 100*|z-Nineteen.place j.s o m| ≤ 9*(j.s.next.B:ℤ) := by
    change z ∈ Ten.I j.s.B _ true at band
    have bnd := Ten.in_I.mp band
    simp only [ite_true] at bnd
    rw [abs_le] at delta
    rcases le_total 0 (z-Nineteen.place j.s o m) with h|h
    · rw [abs_of_nonneg h];omega
    rw [abs_of_nonpos h];omega
  have up : 4*j.s.high ≤ attribSpan j.s :=
    le_trans ((mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6) zero_le).trans
      le_add_self) (inside_full j.s)
  exact dry _ last _ inside z dist u cost (past.trans_le (add_le_add_right up _)) hurt

theorem priorPaid (start : j.startBirth) (dry : Dry (g:=g) j o t)
    (byThen : v ≤ t) {i : Address j.s} (near : -1 ≤ i.val ∧ i.val ≤ j.s.Q)
    (live : (col j (axis j o) i.val v).kind.live) :
    ∃ q r, ⌊q⌋₊ < ⌊v⌋₊ ∧ q+j.s.low/4 ≤ v ∧ r < q ∧ r+j.s.low ≤ v ∧
      col j (axis j o) i.val q = col j (axis j o) i.val r ∧ j.present (Pressure.body j (axis j o) i.val) q ∧
      Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val v) := by
  let z := Pressure.body j (axis j o) i.val
  obtain ⟨b,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite z v
  change j.h z v = j.h z b at eq
  change (j.cell (j.h z v)).2.kind.live at live
  rw [eq] at live
  have checked := dryGuard dry (early.trans byThen) (i:=i) near
  have old : ¬ Control.firstRead (j.data z b) := fun h => live.2 h.1
  have on : j.present z b := ((Assembly.receiver.design g).present _ _).mpr live.1
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old start checked sw on old
  have lower := Fourteen.lower j.ok.2 stamp next present (own_guard _ checked)
  obtain ⟨q,rq,lag,_,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  have delay : q + j.s.low/4 ≤ b := lag
  have qv : q < b := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le delay
  change j.h z q = j.h z r at seen
  refine ⟨q,r,?_,delay.trans early,rq,lower.trans early,?_,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (Assembly.receiver.design g).qread j.w j.n) sw
    rw [date] at qv early
    exact lt_of_lt_of_le ((Nat.floor_lt (by exact zero_le)).mpr qv) (Nat.le_floor early)
  · change (j.cell (j.h z q)).2 = _
    rw [seen];rfl
  · change j.M.L.present (j.h z q)
    rw [seen];exact present
  change Follows _ (j.cell (j.h z v)).2
  rw [eq]
  exact j.physical _ _ _ act

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

