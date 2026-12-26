module

public import Gacs.Paper.Time19.PressureRipeRangePrice

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i k : ℕ} {d : Bool}
variable {s : Level}

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {q r : Time} {n : ℕ}
variable {z : D s} {w : Input (Control.S s)}


theorem zeroBand (h : farBand s x c n) : |c-x| ≤ 1900*big s.plan s.n := by
  exact le_trans (le_add_of_nonneg_right (by unfold big; positivity)) h

theorem wideI (h : farBand j.s x c n) (i : Address j.s)
    (m : y ∈ Ten.I j.M.B (body j c i.val) true) :
    Lift21.left p.plan j.n x ≤ y ∧ y < Lift21.right p.plan j.n x := by
  have L : |c-x| ≤ 1900*big p.plan j.n := zeroBand h
  have R : |body j c i.val - c| ≤ 5*big p.plan j.n := by
    have B : big p.plan j.n = (j.s.Q:ℤ)*j.s.B := by exact_mod_cast (limits j.s).1
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    rw [body,add_sub_cancel_left,abs_mul,abs_of_pos pos,B,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pos.le
    have a := i.property
    rw [Set.mem_Ico] at a
    unfold center
    rw [abs_le]
    omega
  have pos : 0 < B p.plan.R j.n := (scales_pos p.plan.large _).1
  have bnd : 23*B p.plan.R j.n ≤ B p.plan.R (j.n+1) := (Eleven.step p.plan.large _).bigW
  have lim := Ten.in_I.mp (show y ∈ Ten.I (B p.plan.R j.n) _ true from m)
  unfold big at L R
  rw [abs_le] at L R
  norm_num [Lift21.left,Lift21.right,Lift21.guard,C₂,Twelve.span₀] at lim ⊢
  omega

theorem bandGuard (loc : LocalInput j.trial p.orbit j.n x j.w)
    (h : farBand j.s x c n) (i : Address j.s) (dt : t ≤ byFinish p.plan j.n) :
    Fourteen.guard j.M j.h (body j c i.val) t true := by
  apply Fourteen.cover
  rintro u _ hu ⟨z,k,bad⟩
  obtain ⟨l,r⟩ := wideI h i k
  have enough : t+3*j.s.high ≤ endDate p.plan j.n := by
    refine le_trans ?_ (reserveSpan _ _ dt)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 6) zero_le) _
  apply loc.clean z l r u (hu.trans enough) _
  · rw [← loc.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (endDate p.plan j.n:Time) < Ysize p.plan j.n*H p.plan j.n by
    unfold H
    exact_mod_cast paidToZero p.plan j.n).trans_le le_add_self

theorem priorWide (start : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (space : farBand j.s x c n) (byThen : t ≤ byFinish p.plan j.n) {i : Address j.s}
    (live : (col j c i.val t).kind.live) :
    ∃ q r, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+j.s.low/4 ≤ t ∧ r < q ∧ r+j.s.low ≤ t ∧
      col j c i.val q = col j c i.val r ∧ j.present (body j c i.val) q ∧
      Follows (atCol j c i.val q) (col j c i.val t) := by
  let z := body j c i.val
  obtain ⟨v,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite z t
  change j.h z t = j.h z v at eq
  change (j.cell (j.h z t)).2.kind.live at live
  rw [eq] at live
  have checked := bandGuard loc space i (early.trans byThen)
  have old : ¬ Control.firstRead (j.data z v) := fun h => live.2 h.1
  have on : j.present z v := (p.present _ _).mpr live.1
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old start checked sw on old
  have lower := Fourteen.lower j.ok.2 stamp next present (own_guard _ checked)
  obtain ⟨q,rq,lag,_,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  have delay : q + j.s.low/4 ≤ v := lag
  have qv : q < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le delay
  change j.h z q = j.h z r at seen
  refine ⟨q,r,?_,delay.trans early,rq,lower.trans early,?_,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    rw [date] at qv early
    exact lt_of_lt_of_le ((Nat.floor_lt (by exact zero_le)).mpr qv) (Nat.le_floor early)
  · change (j.cell (j.h z q)).2 = _
    rw [seen];rfl
  · change j.M.L.present (j.h z q)
    rw [seen];exact present
  change Follows _ (j.cell (j.h z t)).2
  rw [eq]
  exact j.physical _ _ _ act

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
