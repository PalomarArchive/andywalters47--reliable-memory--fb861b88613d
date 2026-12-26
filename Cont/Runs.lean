module

public import Cont.Marked
public import Cont.Lives
public import Cont.Body
public import Gacs.Paper.Gap15.ClockMarkCount

/-! **The center of a marked row reads a full run of marks.** The counts of like-marked neighbours grow by one every two dwells
(`row_count`), and the center of a fresh row has more than Q ages to go. So no member of a row under the order clears its mark
(`Control.cleared`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m₀ w₀ u : ℕ} {s t : Time} {x : ℤ}

/-- A claim is a member with this origin. -/
theorem claim_own : claim j z k t ↔ Gap15.belonging j.A z (pt j z k) t := by
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  constructor
  · intro c
    refine ⟨?_,c.1⟩
    change z+k*(j.s.B:ℤ)-(j.markAt (pt j z k) t).addr.val*(j.s.B:ℤ) = z
    rw [c.2]; exact add_sub_cancel_right _ _
  · intro o
    refine ⟨o.2,?_⟩
    have h : z+k*(j.s.B:ℤ)-(j.markAt (pt j z k) t).addr.val*(j.s.B:ℤ) = z := o.1
    apply mul_right_cancel₀ B
    linarith

/-- A member which is never at age 0 gains at most 2n+2 ages in n dwells. -/
theorem run_drift (r : MemberRun j.A x s t) (length : t ≤ s+(n:Time)*j.s.high)
    (up₀ : ∀ v ∈ Set.Icc s t, (j.A.F (j.h x v)).age.val ≠ 0) :
    (j.A.F (j.h x t)).age.val ≤ (j.A.F (j.h x s)).age.val+2*n+2 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span r g length
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |Fourteen.offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have k : (age i).val ≠ 0 := up₀ _ ⟨(g.point (Nat.le_of_succ_le l)).1,(g.point (Nat.le_of_succ_le l)).2.1⟩
      have h := (ordinary_upper m).resolve_right (fun q => k q.1)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  omega

/-- A whole row under the order lies in one period. -/
theorem members_of (w : whole j z a n) (late : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → lateOrder j (pt j z k) (date a n)) :
    members j.r j.h z (date a n) := by
  have c := w.cohort
  refine ⟨c.1,⟨c.1.1,fun i (l : i+1 < j.s.Q) => ?_⟩,c.2⟩
  have link := c.1.1.2 i l
  have old (i : ℕ) (l : i < j.s.Q) : (stateRow j.r j.h z (date a n) i).age.val ≠ 0 := fun e => by
    have h := (late i (by omega) (by omega)).2.2
    change j.s.U-2*j.s.Q < (stateRow j.r j.h z (date a n) i).age.val at h
    omega
  rcases link.2.2.1 with work|cross
  · exact work.1
  · rcases cross.crossing with ⟨_,h⟩|⟨_,h⟩
    · exact (old i (by omega) h.1).elim
    · exact (old (i+1) l h.1).elim

namespace Window
variable (W : Window j z a N)
include W

theorem views (k0 : 0 ≤ k) (kQ : k < j.s.Q) (l : date a 0 ≤ t) (h : t ≤ date a N) : viewed j.A (pt j z k) t := fun v vt tv =>
  W.tests k (by omega) (by omega) v (by
    refine l.trans (tv.le.trans ?_)
    change v+j.s.high ≤ v+4*j.s.high
    gcongr
    calc j.s.high = 1*j.s.high := (one_mul _).symm
      _ ≤ 4*j.s.high := by gcongr; norm_num) (vt.trans h)

/-- **The center has a full run in its last two ages.** -/
theorem centre_run (early : highN j.s ≤ m₀) (base : Fresh j z a m₀) (size : 1000 ≤ j.s.Q) (mu : m₀ ≤ u) (uN : u ≤ N)
    (rows : ∀ i, m₀ ≤ i → i ≤ u → whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → lateOrder j (pt j z k) (date a i))
    (old : j.s.U ≤ (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val+2) :
    ∃ dir, ((j.cell (j.A.h (pt j z (center j.s)) (date a u))).2.doomDepth dir).val = healSpan := by
  have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  have H := highN_pos j
  -- the dates between are like the grid dates
  have at' (w : Time) (h : w ∈ Set.Icc (date a m₀) (date a u)) : ∃ i, m₀ ≤ i ∧ i ≤ u ∧ ∀ x, j.A.h x w = j.A.h x (date a i) := by
    obtain ⟨i,x,y,_,e⟩ := grid_of (j := j) h.1 h.2
    exact ⟨i,x,y,e⟩
  have low : (j.A.F (j.A.h (pt j z (center j.s)) (date a m₀))).age.val+j.s.Q ≤ j.s.U := by
    obtain ⟨m',e,q0,cold0,l⟩ := base.before
    subst e
    exact W.below_step c0 cQ early (by omega) q0 (base.row _ c0 cQ).1 cold0 l
  have H1 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have far : m₀+84*highN j.s ≤ u := by
    by_contra! near
    have run : MemberRun j.A (pt j z (center j.s)) (date a m₀) (date a u) := by
      refine ⟨j.ground,date_le.mpr mu,fun w h => ?_,fun w h => (W.views c0 cQ ((date_le.mpr (Nat.zero_le _)).trans h.1)
        (h.2.trans (date_le.mpr uN)) w le_rfl (lt_add_of_pos_right _ H1)).2⟩
      obtain ⟨i,x,y,e⟩ := at' w h
      unfold member
      rw [e]
      exact ((rows i x y).2 _ c0 cQ).1
    have := run_drift (n := 84) run (by
      rw [← high_cast]
      calc date a u ≤ date a (m₀+84*highN j.s) := date_le.mpr near.le
        _ = _ := by rw [date_add]; push_cast; rfl) (fun v h => by
      obtain ⟨i,x,y,e⟩ := at' v h
      change (j.A.F (j.A.h (pt j z (center j.s)) v)).age.val ≠ 0
      rw [e]
      have := ((rows i x y).2 _ c0 cQ).2.2
      change j.s.U-2*j.s.Q < (j.A.F (j.A.h (pt j z (center j.s)) (date a i))).age.val at this
      omega)
    change (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val ≤ (j.A.F (j.A.h (pt j z (center j.s)) (date a m₀))).age.val+2*84+2 at this
    omega
  have same (w : Time) (i : ℕ) (e : ∀ x, j.A.h x w = j.A.h x (date a i)) : stateRow j.r j.h z w = stateRow j.r j.h z (date a i) := by
    funext n
    unfold stateRow
    rw [show j.h (Nineteen.place j.s z n) w = j.h (Nineteen.place j.s z n) (date a i) from e _]
  have full := row_count (j := j) (o := z) (c := date a m₀) (b := date a u)
    (fun w h => by
      obtain ⟨i,x,y,e⟩ := at' w h
      have m := members_of (rows i x y).1 (rows i x y).2
      unfold members at m ⊢
      rw [same w i e]
      refine ⟨m.1,m.2.1,fun n l => ⟨?_,(m.2.2 n l).2⟩⟩
      rw [show j.h (Nineteen.place j.s z n) w = j.h (Nineteen.place j.s z n) (date a i) from e _]
      exact (m.2.2 n l).1)
    (fun w h k kQ => by
      obtain ⟨i,x,y,e⟩ := at' w h
      rw [same w i e]
      exact ((rows i x y).2 k (by omega) (by omega)).2.1)
    (fun k kQ w h => W.views (k := k) (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans h.1) (h.2.trans (date_le.mpr uN)))
    (date_le.mpr mu) 42 (j.s.Q/2) (by omega) (date a u) ⟨by
      change date a m₀+((42:ℕ):Time)*(2*j.s.high) ≤ _
      rw [← high_cast]
      calc date a m₀+((42:ℕ):Time)*(2*(highN j.s:Time)) = date a (m₀+84*highN j.s) := by rw [date_add]; push_cast; ring
        _ ≤ _ := date_le.mpr far,le_rfl⟩
  have cap := ((j.cell (j.A.h (Nineteen.place j.s z (j.s.Q/2)) (date a u))).2.doomDepth true).property.2
  have hh : healSpan = 43 := rfl
  rw [mid]
  exact ⟨true,le_antisymm cap (by
    change healSpan ≤ ((j.cell (j.A.h (Nineteen.place j.s z (j.s.Q/2)) (date a u))).2.doomDepth true).val
    omega)⟩

end Window
end
end Gacs.Paper.SteadyBirth
