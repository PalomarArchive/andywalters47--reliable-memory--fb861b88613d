module

public import Cont.Latestep

/-! **The record of a converting row on a real stage**, third part: an arm cell at the last age.

`Hush`: the hypotheses `calm` (no member offer, rival, outside pressure or expiry at the reads of a live row cell) and `plain` (no row
cell has the retire bit) and `wave` (the last ages pass in order).

`Row.ends`: an arm cell which stands at the last age does not stand for three upper dwells: its first call clears a stale pin
(`extension_cold`), its next call is a Finish. With a pin at the first date two dwells are not enough by this argument, so the
record needs the constant 3 here. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {t u w : Time} {D : Bool}

/-- **The quiet of a converting row.** -/
structure Hush (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop where
  calm : ∀ i n, i < j.s.Q → n ≤ N → liveAt j z (spot j D i) (date a n) →
    ¬beset (j.readControl (pt j z (spot j D i)) (date a n)) ∧
    ¬rival (j.readControl (pt j z (spot j D i)) (date a n)) ∧
    ¬extPressure (j.readControl (pt j z (spot j D i)) (date a n)) ∧
    ¬(j.readControl (pt j z (spot j D i)) (date a n)).center.2.expired
  plain : ∀ i n, i < j.s.Q → n ≤ N → (cellAt j z a D i n).doomed = false
  wave : Wave j z a N D

/-- The checks of a standing cell of the row. -/
theorem Watched.runs (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → liveAt j z k (date a i)) :
    Fourteen.IntervalChecks j.A.M j.A.h (pt j z k) (date a m) (date a n) := by
  have g := j.ground
  refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
  · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
    rw [s]
    exact (g.letters _ (all i q e)).1
  · exact (W k k0 kQ b ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add)) (h.trans (date_le.mpr nN))).2

/-- The calls an arm cell at the last age still needs: one to clear a pin, one to finish. -/
def turnWork {s : Level} (D : Bool) (z : Control.D s) : ℕ :=
  if z.kind = .growth D ∧ z.repair.age.val+1 = s.U then (if z.repair.frozen.val = 0 then 1 else 2) else 0

namespace Row
variable (R : Row j z a N D) (Qt : Hush j z a N D)
include R Qt

/-- **An arm cell at the last age finishes within three upper dwells**, if the next position holds a member or stands at the last
age as well. -/
theorem ends (nN : n+3*highN j.s ≤ N) (all : ∀ m, n ≤ m → m ≤ n+3*highN j.s → tArm j z a N D i m)
    (top : tAge j z a D i n+1 = j.s.U)
    (far : i+1 < j.s.Q → ∀ m, n ≤ m → m ≤ n+3*highN j.s →
      tMem j z a N D (i+1) m ∨ (tArm j z a N D (i+1) m ∧ tAge j z a D (i+1) m+1 = j.s.U)) : False := by
  have iQ := (all n le_rfl (by omega)).1
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have ages (q : ℕ) (nq : n ≤ q) (qn : q ≤ n+3*highN j.s) : tAge j z a D i q+1 = j.s.U := by
    have := R.watched.arm_ages nq (by omega) k0 kQ fun r x y => (all r x (by omega)).2.2
    have c := cap (j := j) (z := z) (a := a) (D := D) i q
    unfold tAge cellAt at top c ⊢
    omega
  have run := R.watched.runs k0 kQ nN fun r x y => (all r x y).2.2.live
  have done : turnWork D (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+3*highN j.s)))).2 = 0 := by
    refine Fourteen.ready run (work := fun v => turnWork D (j.cell v).2) (N := 2)
      (fun v => by unfold turnWork; split_ifs <;> omega) ?_ ?_
    · intro b zz l r action
      obtain ⟨q,nq,qn,_,st⟩ := grid_of (j := j) l r
      have f : Follows (j.readControl (pt j z (spot j D i)) b) (j.cell zz).2 := j.physical _ _ _ action
      change turnWork D (j.cell zz).2 = 0 ∨ turnWork D (j.cell zz).2 < turnWork D (j.cell (j.A.h (pt j z (spot j D i)) b)).2
      by_cases h : (j.cell zz).2.kind = .growth D ∧ (j.cell zz).2.repair.age.val+1 = j.s.U
      swap
      · left
        unfold turnWork
        rw [ite_eq_right h]
      right
      have xb : armAt j z D (spot j D i) b := (armAt_congr (st _)).mpr (all q nq qn).2.2
      have g : (j.readControl (pt j z (spot j D i)) b).center.2.kind = .growth D := xb.1
      have live : (j.cell zz).2.kind.live := by
        rw [h.1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      have out : (j.cell zz).2.kind ≠ .member := by rw [h.1]; exact fun h => Kind.noConfusion h
      have no := (arm_motion f (growth_live g) live out).1
      have cold := extension_cold f (growth_live g) live out
      have hc : (cells (j.readControl (pt j z (spot j D i)) b)).center = cellAt j z a D i q := cell_same st
      have old : (cells (j.readControl (pt j z (spot j D i)) b)).center.age.val+1 = j.s.U := by rw [hc]; exact ages q nq qn
      have hot : (cells (j.readControl (pt j z (spot j D i)) b)).center.frozen.val ≠ 0 := fun c =>
        no ((arm_ending g).mpr ⟨(by omega : (cells (j.readControl (pt j z (spot j D i)) b)).center.age.val = j.s.U-1),by
          rw [read_same st]
          refine fun pr => (pressure_cases pr).elim (Qt.calm i q iQ (by omega) (all q nq qn).2.2.live).1 fun h => ?_
          obtain ⟨iq,_,ko,ne⟩ := wait_side (all q nq qn) h
          rcases far iq q nq qn with y|y
          · exact Kind.noConfusion ((show (cellAt j z a D (i+1) q).kind = .member from y.2.2.1).symm.trans ko)
          · exact ne y.2,c⟩)
      have e1 : turnWork D (j.cell zz).2 = 1 := by unfold turnWork; rw [ite_eq_left h,ite_eq_left cold]
      have e2 : turnWork D (j.cell (j.A.h (pt j z (spot j D i)) b)).2 = 2 := by
        unfold turnWork
        have hot' : (j.cell (j.A.h (pt j z (spot j D i)) b)).2.repair.frozen.val ≠ 0 := hot
        rw [ite_eq_left ⟨g,old⟩,ite_eq_right hot']
      rw [e1,e2]
      omega
    · change date a n+(((2:ℕ):Time)+1)*((highN j.s:ℕ):Time) ≤ date a (n+3*highN j.s)
      unfold date
      exact_mod_cast (by omega : a+n+(2+1)*highN j.s ≤ a+(n+3*highN j.s))
  have last := all (n+3*highN j.s) (by omega) le_rfl
  have age := ages (n+3*highN j.s) (by omega) le_rfl
  unfold turnWork at done
  rw [ite_eq_left ⟨last.2.2.1,age⟩] at done
  split_ifs at done

end Row
end
end Gacs.Paper.SteadyBirth
