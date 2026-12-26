module

public import Gacs.Paper.S15.Dwell

/-! Lemma 15.8(b), p.150. Charge each
steep link instead of presupposing the
length inequality. The exceptional count
includes one extra link besides Δ. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {c : Time}

/-- A parallel record of local checks
on the same vertices can be combined
link by link. -/
theorem zip_chain {E F : Event → Event → Prop} (a : Chain E p ps q)
    (b : Chain F p ps q) : Chain (fun i j => E i j ∧ F i j) p ps q := by
  induction a with
  | nil => exact .nil _
  | step e _ ih =>
    cases b with
    | step d k => exact .step ⟨e,d⟩ (ih k)

/-- Link times are nondecreasing on
the p.150 reading too. -/
theorem ordered_step (e : link150 A p q) : p.t ≤ q.t :=
  e.elim (fun h => (displacement A _ _ h).1) (fun h => (germ_data A h).1.le)

/-- The actual count of slow links
times their common cost is bounded by
the full duration of the path. -/
theorem duration (h : Chain (link150 A) p ps q)
    (d : Chain (fun i j => slowStep A i j → i.t+c ≤ j.t) p ps q) :
    p.t + ((ps.length - missed A p ps : ℕ) : Time)*c ≤ q.t := by
  induction h with
  | nil => simp [missed]
  | @step p r q ps e _ ih =>
    cases d with
    | step v k =>
      have u := ih k
      have w := missed_size A r ps
      rw [List.length_cons,missed]
      by_cases t : slowStep A p r
      · rw [ite_eq_left t,zero_add,show ps.length+1-missed A r ps =
          ps.length-missed A r ps+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
          add_comm (_ * c) c,← add_assoc]
        exact (add_le_add_left (v t) _).trans u
      rw [ite_eq_right t,show ps.length+1-(1+missed A r ps) = ps.length-missed A r ps by omega]
      exact (add_le_add_left (ordered_step A e) _).trans u

def price (i k : Event) := slowStep A i k → i.t+A.M.P.lower/2 ≤ k.t

/-- A skirting trace with the local
dwell charges satisfies the printed half
period bound, even if the one further
exception has zero duration. -/
theorem half_time (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q) :
    p.t+((ps.length-(delta+1) : ℕ):Time)*(A.M.P.lower/2) ≤ q.t := by
  have m : Chain (price A) p ps q := weaken f (fun _ _ k e => slow_price A e k)
  have d := duration A h.1 m
  have e : ps.length-(delta+1) ≤ ps.length - missed A p ps := Nat.sub_le_sub_left h.2 _
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) zero_le) _).trans d

/-- In the absence of any transfers,
every slow link is a full vertical step,
so the factor one half can be removed. -/
theorem full_time (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q)
    (v : Chain (fun i j => ¬transfers A i j) p ps q) :
    p.t+((ps.length-(delta+1) : ℕ):Time)*A.M.P.lower ≤ q.t := by
  have m : Chain (fun i j => slowStep A i j → i.t+A.M.P.lower ≤ j.t) p ps q := by
    apply weaken (zip_chain f v)
    rintro i j ⟨a,b⟩ ((t|t)|t)
    · exact a t
    · exact False.elim (b (Or.inl t))
    exact False.elim (b (Or.inr t))
  have d := duration A h.1 m
  have e : ps.length-(delta+1) ≤ ps.length - missed A p ps := Nat.sub_le_sub_left h.2 _
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) zero_le) _).trans d

end
end Gacs.Paper.Fifteen
