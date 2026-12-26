module

public import Gacs.Paper.S17.LaneExpiry

/-! §20.2 requires the change in the actual decoded letter. Derive the two ways the final change can occur without any premise on either age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof

/-- A switch with a nonempty left interval changes the
held value, including a transition to vacancy. -/
theorem different {S : Type} {f : History ℤ S} {c : S} (g : switch f x v)
    (l : leftValue f x v c) : f x v ≠ c := by
  rcases g with rfl|⟨w,a,b⟩
  · obtain ⟨_,k,_⟩ := l
    exact (k.not_ge zero_le).elim
  exact fun eq => b (eq.trans (left_unique l a))

/-- A last reported stamp either yields to the current row,
or expires exactly now and leaves a vacant letter. In the
second case the entire half-open lookback is candidate-free. -/
theorem effect {z : Time} (d : discrete h) (m : ¬marked s L h x v) (visible : unobstructed r h x v)
    (z₀ : priorStamp r h x z v)
    (diff : decoded r h x v ≠ fromRow r h x z) :
    (candidate r h x v ∧ decoded r h x v = fromRow r h x v ∧
      fromRow r h x z ≠ fromRow r h x v) ∨
    (v = z+Nineteen.lookback s ∧
      (∀ t ∈ Set.Ioc z v, ¬candidate r h x t) ∧ decoded r h x v = U.L.vacancy.vac) := by
  by_cases w : candidate r h x v
  · have l : Nineteen.last r h x v v :=
      ⟨le_rfl,lt_add_of_pos_right _ (positive s),w,fun _ a b => (a.not_ge b).elim⟩
    have row := at_last r h d l m visible
    exact .inl ⟨w,row,fun e => diff (row.trans e.symm)⟩
  have no : ∀ t ∈ Set.Ioc z v, ¬candidate r h x t := by
    rintro t ⟨zt,tv⟩
    rcases tv.eq_or_lt with rfl|l
    · exact w
    exact z₀.2.2.2 _ zt l
  have e : v = z+Nineteen.lookback s := by
    rcases z₀.2.1.eq_or_lt with eq|lt
    · exact eq
    exact (diff (at_last r h d ⟨z₀.1.le,lt,z₀.2.2.1,fun t a b => no t ⟨a,b⟩⟩ m visible)).elim
  right
  have gone : ¬(choices r h x ⌊v⌋₊).Nonempty := by
    rintro ⟨t,some⟩
    obtain ⟨tv,k,o⟩ := (in_choices r h x).mp some
    exact no t ⟨lt_of_add_lt_add_right (e.symm.trans_lt k),tv⟩ o
  refine ⟨e,no,?_⟩
  rw [retain r h visible,proposal,ite_eq_right m,dite_eq_right gone]

/-- Direct clear support at the new date gives transparent
handover and a genuine lower row for the occupied old letter. -/
theorem report (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a false) (p : paired r h x a u v) :
    ∃ z, u ≤ z ∧ priorStamp r h x z v ∧
      Nineteen.storedAt r h x z ∧
      decoded r h x u = fromRow r h x z ∧
      ((candidate r h x v ∧ decoded r h x v = fromRow r h x v ∧
        fromRow r h x z ≠ fromRow r h x v) ∨
       (v = z+Nineteen.lookback s ∧
         (∀ t ∈ Set.Ioc z v, ¬candidate r h x t) ∧ decoded r h x v = U.L.vacancy.vac)) := by
  have fr := Twenty.first r h p
  have w := p.2.2.1
  have shown (t : Time) (q : t ∈ Set.Ico u v) :
      decoded r h x t = decoded r h x u := throughout (right_discrete (decoded_grid r h d)) w q.1 q.2
  obtain ⟨z,k,acc,same⟩ := cutoff d w.2.1 fr.2 w.1
    (fun t q => (shown t q).symm ▸ p.2.1)
  have uz := le_of_not_gt fun b => k.2.2.2 _ b w.1 (Twenty.snapshot r h d safe g p).1
  have ll : leftValue (decoded r h) x v (fromRow r h x z) :=
    ⟨z,k.1,fun t a b => same t ⟨max_le a.le (uz.trans a.le),b⟩⟩
  have read := Twenty.read_prior r h safe g (fr.1.trans w.1.le) p.2.2.2
    v le_rfl (lt_add_of_pos_right _ (positive s))
  exact ⟨z,uz,k,acc,left_unique (Twenty.unchanged r h d w) ll,
    effect d read.1 read.2 k (different w.2.1 ll)⟩

end DateProof

end
end Gacs.Paper.Frontier
