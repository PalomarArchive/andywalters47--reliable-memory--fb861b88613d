module

public import Gacs.Paper.S13.Latest

/-! The local consequences of successful §10 tests at
all anchors in a time interval. The calculation assumes
an occupied body and no failing dwell or transition test,
so visibility and clean support must be supplied separately. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Input Period)

variable {S A : Type} {L : Alphabet S A} {Tr : Input S → A} {B : ℕ}
  {P : Period} {h : History ℤ S} {x : ℤ} {T u v : Time}

structure OnTime (L : Alphabet S A) (Tr : Input S → A) (B : ℕ)
    (P : Period) (h : History ℤ S) (x : ℤ) (T : Time) : Prop where
  present : ∀ t, t ≤ T → L.present (h x t)
  dwell : ∀ a, a ≤ T → ¬ Ten.failure L Tr B P h x a .dwell
  trans : ∀ a, a ≤ T → ¬ Ten.failure L Tr B P h x a .trans

/-- A continuously occupied site with no dwell
failure switches within one upper period. -/
theorem timely (r : OnTime L Tr B P h x T) (a : u+P.upper ≤ T) :
    ∃ t, u < t ∧ t ≤ u+P.upper ∧ switch h x t := by
  have low : u ≤ T := le_self_add.trans a
  have pos := P.pos.trans_le P.ordered
  by_contra b
  apply r.trans _ low
  apply Ten.long_central
  refine ⟨u,u+P.upper,le_rfl,?_,?_,r.present u low,le_rfl,b⟩
  · exact ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
  · exact ⟨(lt_add_of_pos_right _ pos).trans_le le_self_add,
      add_le_add_right (by simpa using
        (mul_le_mul_of_nonneg_right (show (1:Time) ≤ 3 by norm_num)
          (show 0 ≤ P.upper from zero_le))) _⟩

/-- Every pair of successive switches that ends in
the interval obeys the upper dwell inequality. -/
theorem within (r : OnTime L Tr B P h x T)
    (l : Seven.nextSwitch h x u v) (e : v ≤ T) : v ≤ u+P.upper := by
  by_contra! d
  obtain ⟨t,i,j,k⟩ := timely r (d.le.trans e)
  exact d.not_ge ((l.2.2 _ i k).trans j)

/-- A switch with its immediately preceding switch
satisfies the real-anchor convention of Definition 10.13
for some anchor in the interval. -/
theorem issue (f : finiteSwitches h) (r : OnTime L Tr B P h x T)
    (b : switch h x u) (l : Seven.nextSwitch h x u v) (e : v ≤ T) :
    ∃ a, a ≤ T ∧ Ten.dates12 L P h x a u v := by
  have p := r.present u (l.1.le.trans e)
  have d := within r l e
  have pos := P.pos.trans_le P.ordered
  by_cases z : u = 0
  · subst u
    refine ⟨0,zero_le,?_,p,l,?_⟩
    · simp [p]
    · rw [two_mul]; exact d.trans (add_le_add_right le_self_add _)
  obtain ⟨w,_,m,g⟩ := prior f (lt_of_le_of_ne zero_le (Ne.symm z)) b
  have less : u-P.upper < u :=
    tsub_lt_self (lt_of_le_of_ne zero_le (Ne.symm z)) pos
  obtain ⟨a,i,j⟩ := exists_between (max_lt m.1 less)
  have wa := (le_max_left _ _).trans_lt i
  have ua := (le_max_right _ _).trans_lt i
  have az := (zero_le.trans_lt wa).ne'
  refine ⟨a,j.le.trans (l.1.le.trans e),?_,p,l,?_⟩
  · rw [ite_eq_right (fun d => az d.1)]
    exact ⟨j,b,fun t k c => le_of_not_gt (fun q => (wa.trans k).not_ge (g t q c))⟩
  · rw [two_mul,← add_assoc]
    exact d.trans (add_le_add_left (tsub_le_iff_right.mp ua.le) _)

/-- A successful transition test at the selected
anchor yields the atomic read with the specified
lower-quarter lag. -/
theorem decision (f : finiteSwitches h) (r : OnTime L Tr B P h x T)
    (b : switch h x u) (l : Seven.nextSwitch h x u v) (e : v ≤ T) :
    Ten.atomic L Tr B P h x u v := by
  obtain ⟨a,c,j⟩ := issue f r b l e
  exact by_contradiction (fun fail => r.trans _ c (Or.inl ⟨u,v,j,fail⟩))

end
end Gacs.Paper.Thirteen
