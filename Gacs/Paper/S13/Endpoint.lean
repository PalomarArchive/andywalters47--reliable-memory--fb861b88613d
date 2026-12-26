module

public import Gacs.Paper.S13.Seen

/-! The exact starting error of EndCell, and a full
prefix of arbitrary damaged records. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {S A : Type} {L : Ten.Alphabet S A} {Tr : Ten.Input S → A}
  {B : ℕ} {P : Ten.Period} {h : History ℤ S} {T t : Time} {n N : ℕ}
  {site : ℕ → ℤ} {F : S → Track Bool}

/-- In a colony in increasing address order, correct
counters outside a damaged prefix give the required
initial supporting strip. -/
theorem good_behind (x : BitRow) (room : n+healSpan ≤ N)
    (same : ∀ i, n ≤ i → i < N → x i = blank N i) :
    block false false n x := by
  intro i a b
  rw [same i a (b.trans_le room)]
  simp only [fits,blank,count,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
  refine ⟨trivial,?_,?_⟩ <;> omega

/-- In the precise one-endcell example, six upper
periods of successful local maintenance with the donor
test suffice, compared with persistence for arbitrarily
many rounds under the literal test. -/
theorem one_corrected (g : rightConstant h) (f : finiteSwitches h)
    (r : ∀ i < 1+healSpan, OnTime L Tr B P h (site i) T)
    (rule : applies L Tr B false site F h (1+healSpan) T)
    (start : track F site h 0 = hit N) (room : 1+healSpan ≤ N)
    (time : 6*P.upper ≤ t) (d : t ≤ T) : (F (h (site 0) t)).field = false := by
  have seed : block false false 1 (track F site h 0) := by
    rw [start]
    exact good_behind _ room (fun i a _ => (one_hit (by
      unfold healSpan delta at room; omega : 3 ≤ N)).1 _ (by omega))
  exact correct_end g f r rule seed (by decide)
    (by simpa [after] using time) d 0 (by decide)

end
end Gacs.Paper.Thirteen
