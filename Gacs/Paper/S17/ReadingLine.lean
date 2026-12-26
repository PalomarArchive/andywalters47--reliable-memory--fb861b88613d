module

public import Gacs.Paper.S17.ArmExtent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! G → localized 16.1. Recover an actual forward continuation from an earlier live observation through each donor edge to the observed member. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- At the earlier date the selected column is already
alive. It will lead, without a dead intervening switch, to
the indicated member observation. -/
def heldFrom (A : Scene s S D) (o : ℤ) (t : Time) (stop : Event) :=
  t ≤ stop.t ∧ belonging A o stop.x stop.t ∧
    ∀ u ∈ Set.Icc t stop.t, (atCell A ⟨stop.x,u⟩).kind.live

/-- An actual remaining path, including grants across which
the identity of the column changes. -/
def linksTo (A : Scene s S D) (a : Time) (o : ℤ) (t : Time) (end' : Event) (n : ℕ) :=
  ∃ z : Event, heldFrom A o t z ∧ ∃ k ≤ n, Path A a o z end' k

/-- Before the first activation, absence of any dead switch
gives the whole surviving column, including its end date. -/
theorem initial_segment (d : Column A x a b) (law : Table A)
    (unbroken : Column.unbroken A x a b)
    (old : belonging A o x b) (len : a+s.high < t) (early : t ≤ b) :
    heldFrom A o t ⟨x,b⟩ := by
  refine ⟨early,old,?_⟩
  intro u l
  have seen : presentResidue A x b (index (atCell A ⟨x,b⟩).toHead) :=
    ⟨by rw [old.2]; trivial,rfl⟩
  rw [←d.high] at len
  exact (d.preserved law unbroken (len.trans_le l.1) l.2 le_rfl seen).1

/-- Dates strictly inside an old read and its installation
are charged as exceptions. Each costs at most one upper dwell.
There is no need to move a test backward through a guessed grant. -/
theorem Path.sample {first last : Event}
    (d : Path A a o first last i) (law : Table A)
    (c : Column A first.x a first.t) (same : Column.unbroken A first.x a first.t)
    (live : belonging A o first.x first.t) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal ((i:ℝ)*s.high) ∧
      ∀ t : Time, a+s.high < t → t ≤ last.t → (t:ℝ) ∉ E → linksTo A a o t last i := by
  induction d with
  | root =>
    refine ⟨∅,by simp,?_⟩
    exact fun _ l e _ => ⟨_,initial_segment c law same live l e,0,le_rfl,.root⟩
  | @extend x u v t n j p g moved ih =>
    obtain ⟨E,cost,h⟩ := ih
    refine ⟨E ∪ Set.Ioo (u:ℝ) (v:ℝ),?_,?_⟩
    · have recent := moved.early
      rw [g.high] at recent
      have duration : (v:ℝ) - (u:ℝ) ≤ s.high :=
        sub_le_iff_le_add'.mpr (by exact_mod_cast recent.le)
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Ioo]
      refine (add_le_add cost (ENNReal.ofReal_le_ofReal duration)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),Nat.cast_succ,add_mul,one_mul]
    intro z warm before good
    rcases le_or_gt z u with prev|after
    · obtain ⟨w,k,m,small,path⟩ := h z warm prev (fun x => good (Or.inl x))
      exact ⟨w,k,m+1,Nat.succ_le_succ small,.extend path g moved⟩
    have seen : v ≤ z := le_of_not_gt (fun q =>
      good (Or.inr ⟨NNReal.coe_lt_coe.mpr after,NNReal.coe_lt_coe.mpr q⟩))
    refine ⟨⟨x,t⟩,⟨before,moved.kept t ⟨moved.latest,le_rfl⟩,?_⟩,0,Nat.zero_le _,.root⟩
    intro r l
    have now := moved.kept r ⟨seen.trans l.1,l.2⟩
    rw [now.2]
    trivial

end
end Gacs.Paper.Seventeen.Locus
