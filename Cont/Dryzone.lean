module

public import Cont.Rowgone
public import Cont.Holes
public import Cont.Rightfill

/-! **A dry zone around a base.** No lower damage from 4.1 body widths left of x to 5.1 right of it, over the dates of a strip and three
lower dwells on both sides. This is what the wide guard gives when no lower damage happens. Every condition on the ground which the proofs
about the rows around x ask for follows from it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {x z y : ℤ} {a N r n : ℕ} {lo : Time}

/-- No lower damage around x from lo to the correction after the date N. -/
structure Dryzone (j : Stage p d) (x : ℤ) (a N : ℕ) (lo : Time) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  start : lo+57000000*j.s.high ≤ date a 0
  dry : ∀ w, 10*x-36*(j.s.next.B:ℤ) ≤ 10*w → 10*w < 10*x+46*(j.s.next.B:ℤ) → ∀ t, lo < t+3*j.s.high →
    t ≤ splitEnd j.s (date a N)+3*j.s.high → j.h w t ∉ j.L.L.bad

theorem wide_body (j : Stage p d) : (0:ℤ) < j.s.B ∧ 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) ∧ (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B := by
  refine ⟨by exact_mod_cast (limits j.s).2.1,?_,by rw [(limits j.s).1]; push_cast; ring⟩
  rw [(limits j.s).1]
  exact_mod_cast Nat.mul_le_mul_right j.s.B (stages j.s).1

theorem strip_top {t : Time} (t2 : t ≤ date a N+3*j.s.high) : t ≤ splitEnd j.s (date a N)+3*j.s.high :=
  t2.trans (add_le_add_left (FinishSpan.end_later j.s (date a N)) _)

namespace Dryzone
variable (D : Dryzone j x a N lo)
include D

theorem part (h : r+n ≤ N) : Dryzone j x (a+r) n lo where
  fund := D.fund
  warm := by have := D.warm; omega
  start := D.start.trans (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega))
  dry w w1 w2 t t1 t2 := D.dry w w1 w2 t t1 (t2.trans (add_le_add_left (splitEnd_mono j.s (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr h)) _))

/-- A date near the strip is a date of the zone. -/
theorem soon {t : Time} (t1 : date a 0 < t+9*j.s.high) : lo < t+3*j.s.high := by
  have s := D.start
  have h0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rify at s t1 h0 ⊢
  linarith

theorem band (l : x-2*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+2*(j.s.next.B:ℤ)) : j.clearBand z lo (splitEnd j.s (date a N)) := by
  intro w r t t1 t2
  unfold Stage.reach at r
  exact D.dry w (by omega) (by omega) t t1 t2

theorem band_wide (l : x-2*(j.s.next.B:ℤ) ≤ z+j.s.B) (h : z ≤ x+2*(j.s.next.B:ℤ)) : j.clearBand z lo (splitEnd j.s (date a N)) := by
  have B := wide_body j
  intro w r t t1 t2
  unfold Stage.reach at r
  exact D.dry w (by omega) (by omega) t t1 t2

theorem clean (l : x-3*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+3*(j.s.next.B:ℤ)) : Clean j z a N := by
  have B := wide_body j
  refine clean_of_dry D.fund D.warm fun w b t t1 t2 => D.dry w ?_ ?_ t (D.soon t1) (strip_top t2) <;> · unfold box at b; omega

theorem site (l : x-3*(j.s.next.B:ℤ) ≤ y+10*(j.s.B:ℤ)) (h : y ≤ x+4*(j.s.next.B:ℤ)+10*(j.s.B:ℤ)) : Site j y a N := by
  have B := wide_body j
  refine site_of_dry D.fund D.warm fun w m t t1 t2 => ?_
  rw [abs_le] at m
  exact D.dry w (by omega) (by omega) t (D.soon t1) (strip_top t2)

theorem arms (l : x-2*(j.s.next.B:ℤ) ≤ z+j.s.B) (h : z ≤ x+2*(j.s.next.B:ℤ)+j.s.B) : armSites j z a N := by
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

theorem rim (l : x-2*(j.s.next.B:ℤ) ≤ z+j.s.B) (h : z ≤ x+2*(j.s.next.B:ℤ)+j.s.B) : j.rimClear z lo (date a N) := by
  have B := wide_body j
  rintro y ⟨i,on,near⟩ v deep last
  apply Fourteen.cover
  rintro u l' h' ⟨w,loc,bad⟩
  have lb : lo < u+3*j.s.high := by
    change v < u+4*j.s.high at l'
    rw [show u+4*j.s.high = u+3*j.s.high+j.s.high by ring] at l'
    exact lt_of_add_lt_add_right (deep.trans l')
  have i1 : (i:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) B.1.le
  have i0 : (0:ℤ) ≤ (i:ℤ)*j.s.B := by positivity
  have p : Nineteen.place j.s z i = z+i*j.s.B := rfl
  rw [p,abs_le] at near
  rw [← B.2.2] at i1
  refine D.dry w ?_ ?_ u lb (h'.trans (add_le_add_left (last.trans (FinishSpan.end_later j.s (date a N))) _)) bad <;>
  · have m := Ten.in_I.mp loc
    simp only [ite_true] at m
    change 10*y-31*(j.s.B:ℤ) ≤ 10*w ∧ 10*w < 10*y+41*(j.s.B:ℤ) at m
    omega

theorem far (l : x-2*(j.s.next.B:ℤ) ≤ z+2*(j.s.next.B:ℤ)) (h : z+3*(j.s.next.B:ℤ) ≤ x+2*(j.s.next.B:ℤ)) : farSide j z a N lo := by
  have B := wide_body j
  intro b b1 b2
  rw [← B.2.2] at b1 b2
  exact ⟨D.arms (by omega) (by omega),D.rim (by omega) (by omega)⟩

theorem landLeft (l : x-(j.s.next.B:ℤ) ≤ z) (h : z ≤ x) : landClean j z a N := by
  have B := wide_body j
  intro w w1 w2
  rw [add_mul,← B.2.2] at w1
  rw [← B.2.2] at w2
  exact D.clean (by omega) (by omega)

theorem landRight (l : x ≤ z) (h : z ≤ x+(j.s.next.B:ℤ)) : SteadyBirth.landRight j z a N := by
  have B := wide_body j
  intro w w1 w2
  rw [← B.2.2] at w1 w2
  exact D.clean (by omega) (by omega)

theorem bodies (l : x-(j.s.next.B:ℤ) ≤ z+j.s.B) (h : z ≤ x+(j.s.next.B:ℤ)+j.s.B) :
    ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N := fun l l1 l2 => by
  have B := wide_body j
  have k1 : l*(j.s.B:ℤ) ≤ (3*(j.s.Q:ℤ))*j.s.B := mul_le_mul_of_nonneg_right l2.le B.1.le
  have k2 : (-2*(j.s.Q:ℤ))*j.s.B ≤ l*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right l1 B.1.le
  rw [mul_assoc,← B.2.2] at k1 k2
  refine D.site ?_ ?_ <;> unfold pt <;> omega

end Dryzone
end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z : ℤ} {a N : ℕ} {lo : Time}

theorem Dryzone.row (D : Dryzone j x a N lo) (l : x-3*(j.s.next.B:ℤ) ≤ z) (h : z ≤ x+3*(j.s.next.B:ℤ)) :
    dryRow j z lo (date a N) := by
  have B := wide_body j
  intro y y1 t t1 t2
  rw [Ten.in_I] at y1
  simp only [Bool.false_eq_true,ite_false] at y1
  exact D.dry y (by omega) (by omega) t (t1.trans_le le_self_add) (strip_top (t2.trans le_self_add))

end
end Gacs.Paper.SteadyBirth
