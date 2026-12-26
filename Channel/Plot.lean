module

public import Channel.Fillleft
public import Cont.Calmleft
public import Cont.Machinery
public import Cont.Dryzone

/-! CLAUDE_1, 24 December 2026. §21.4. **The short gap in the real dates.** The ground is dry from 3.1 body widths left of x to 4.1 right of it.
Two rows stand there, less than two bodies apart, from S to H. Then from L on, a fixed multiple of Q upper dwells after S, one arm fills the gap,
whatever stood there at S. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000

variable {p : Design} {d : ℝ} {j : Stage p d} {x z y e r : ℤ} {a N m n K : ℕ} {lo S L H t : Time}

/-- No lower damage around x from lo to the date N, on the zone which one guard of the task sees. -/
structure Plot (j : Stage p d) (x : ℤ) (a N : ℕ) (lo : Time) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  start : lo+57000000*j.s.high ≤ date a 0
  dry : ∀ w, 10*x-31*(j.s.next.B:ℤ) ≤ 10*w → 10*w < 10*x+41*(j.s.next.B:ℤ) → ∀ t, lo < t+3*j.s.high →
    t ≤ date a N+3*j.s.high → j.h w t ∉ j.L.L.bad

namespace Plot
variable (D : Plot j x a N lo)
include D

theorem part (h : m+n ≤ N) : Plot j x (a+m) n lo where
  fund := D.fund
  warm := by have := D.warm; omega
  start := D.start.trans (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega))
  dry w w1 w2 t t1 t2 := D.dry w w1 w2 t t1 (t2.trans (add_le_add_left (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr h) _))

theorem soon {t : Time} (t1 : date a 0 < t+9*j.s.high) : lo < t+3*j.s.high := by
  have s := D.start
  have h0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rify at s t1 h0 ⊢
  linarith

theorem clean (l : x-3*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+3*(j.s.next.B:ℤ)) : Clean j z a N := by
  have B := wide_body j
  refine clean_of_dry D.fund D.warm fun w b t t1 t2 => D.dry w ?_ ?_ t (D.soon t1) t2 <;> · unfold box at b; omega

theorem site (l : x-3*(j.s.next.B:ℤ) ≤ y+10*(j.s.B:ℤ)) (h : y ≤ x+4*(j.s.next.B:ℤ)+10*(j.s.B:ℤ)) : Site j y a N := by
  have B := wide_body j
  refine site_of_dry D.fund D.warm fun w m t t1 t2 => ?_
  rw [abs_le] at m
  exact D.dry w (by omega) (by omega) t (D.soon t1) t2

theorem arms (l : x-2*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+2*(j.s.next.B:ℤ)) : armSites j z a N := by
  have B := wide_body j
  intro b k kQ
  have k1 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)+1)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B.1.le
  have k2 : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
  rw [add_mul,one_mul,← B.2.2] at k1
  refine ext_site (D.site ?_ ?_) <;> unfold Ext.spot endOf pt sign <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · have e : z+0*(j.s.B:ℤ)+-1*(k:ℤ)*j.s.B = z-k*j.s.B := by ring
    rw [e]; omega
  · have e : z+((j.s.Q:ℤ)-1)*(j.s.B:ℤ)+1*(k:ℤ)*j.s.B = z+(j.s.Q:ℤ)*j.s.B-j.s.B+k*j.s.B := by ring
    rw [e,← B.2.2]; omega
  · have e : z+0*(j.s.B:ℤ)+-1*(k:ℤ)*j.s.B = z-k*j.s.B := by ring
    rw [e]; omega
  · have e : z+((j.s.Q:ℤ)-1)*(j.s.B:ℤ)+1*(k:ℤ)*j.s.B = z+(j.s.Q:ℤ)*j.s.B-j.s.B+k*j.s.B := by ring
    rw [e,← B.2.2]; omega

theorem rim (l : x-2*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+2*(j.s.next.B:ℤ)) : j.rimClear z lo (date a N) := by
  have B := wide_body j
  refine j.outer_rim fun w r t t1 t2 => ?_
  unfold Stage.reach at r
  exact D.dry w (by omega) (by omega) t t1 t2

/-- **A row which stands on the plot** is a row record, one dwell later. -/
theorem upstand (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    (l : x-2*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+2*(j.s.next.B:ℤ)) (up : ∀ i, i ≤ N → whole j z a i) (len : highN j.s+n ≤ N) :
    Upstand j z lo (a+highN j.s) (43*highN j.s) n := by
  have B := wide_body j
  have P := D.part len
  refine ⟨P.clean (by omega) (by omega),P.arms l h,?_,P.rim l h,?_,K,R,wide,le_rfl,fun i _ iN => ?_⟩
  · exact ((D.clean (z := z) (by omega) (by omega)).dry (m := highN j.s) (n := n) le_rfl len
      (fun i _ i2 => (up i (i2.trans len)).upright.not_hot)).window
  · refine lt_of_lt_of_le ?_ P.start
    have h0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left h0 (by norm_num)) lo
  · rw [whole_shift]; exact up _ (by omega)

end Plot
end
end Gacs.Paper.SteadyBirth
