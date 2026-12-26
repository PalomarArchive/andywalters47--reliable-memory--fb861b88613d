module

public import Gacs.Paper.S05.Parity

/-! Gács Example 5.15, (5.13), p. 48. Enumerate the
corrupted positions in increasing order. If their set
is identified, the first ν moments determine every error
value. This also proves uniqueness of bounded correction. -/

@[expose] public section

namespace Gacs.Paper.RS
noncomputable section

variable {K : Type} [Field K] {N t : ℕ} (P : Points K N)

def index (E : Finset (Fin N)) := (E.orderIsoOfFin rfl).toEquiv

def selected (E : Finset (Fin N)) : Points K E.card :=
  restrict P (fun i => (index E i).val) (Subtype.val_injective.comp (index E).injective)

def takeAt (E : Finset (Fin N)) (v : Block K N) : Block K E.card :=
  fun i => v (index E i).val

def scatter (E : Finset (Fin N)) (v : Block K E.card) : Block K N :=
  fun i => if h : i ∈ E then v ((index E).symm ⟨i,h⟩) else 0

def repairAt (E : Finset (Fin N)) (y : Block K N) :=
  y - scatter E (solve (selected P E) (fun j => moment P y j.val))

/-- Scattering the extracted errors reconstructs a vector
supported on those positions. -/
theorem scatter_take (E : Finset (Fin N)) (v : Block K N) (h : ∀ i ∉ E, v i = 0) :
    scatter E (takeAt E v) = v := by
  funext i
  by_cases e : i ∈ E
  · simp only [scatter,dite_eq_left e,takeAt,Equiv.apply_symm_apply]
  · rw [scatter,dite_eq_right e,h i e]

/-- A moment is additive under subtraction of two words. -/
theorem moment_sub (y c : Block K N) (j : ℕ) :
    moment P (y-c) j = moment P y j - moment P c j := by
  simp only [moment,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

/-- When a vector is supported in E its moments are sums
over just the points enumerating E. -/
theorem moment_selected (E : Finset (Fin N)) (v : Block K N)
    (h : ∀ i ∉ E, v i = 0) (j : ℕ) :
    moment (selected P E) (takeAt E v) j = moment P v j := by
  let f : Fin N → K := fun i => v i * P.α i ^ (j+1)
  calc
    _ = ∑ i : ↥E, f i.val := (index E).sum_comp (fun i => f i.val)
    _ = ∑ i ∈ E, f i := Finset.sum_coe_sort E f
    _ = _ := Finset.sum_subset (Finset.subset_univ E)
      (fun i _ no => by simp only [f,h i no,zero_mul])

variable [DecidableEq K] {P} {y c : Block K N}

/-- Outside the actual difference set, the error is zero. -/
theorem outside (i : Fin N) (e : i ∉ differences y c) : (y-c) i = 0 := by
  rw [Pi.sub_apply,sub_eq_zero]
  exact not_not.mp (mt (differs_iff i).mpr e)

/-- On the enumerated error positions, every error value is
nonzero. These are the Yᵣ in the paper. -/
theorem errors_nonzero (y c : Block K N) (i : Fin (differences y c).card) :
    takeAt (differences y c) (y-c) i ≠ 0 :=
  sub_ne_zero.mpr ((differs_iff _).mp (index (differences y c) i).property)

/-- Equation (5.13). Each available syndrome equals its
moment of the nonzero error values alone. -/
theorem syndrome (ok : valid P t c) (y : Block K N) (j : ℕ) (lt : j < 2*t) :
    moment P y j = moment (selected P (differences y c)) (takeAt (differences y c) (y-c)) j := by
  rw [moment_selected P _ _ outside,moment_sub,ok j lt,sub_zero]

/-- When the true set of errors is known and has size
at most 2t, solving (5.13) and subtracting recovers the
original word. -/
theorem known_errors (ok : valid P t c) (near : apart (2*t) y c) :
    repairAt P (differences y c) y = c := by
  let E := differences y c
  have h : (fun j : Fin E.card => moment P y j.val) =
      (fun j => moment (selected P E) (takeAt E (y-c)) j.val) :=
    funext fun j => syndrome ok y j.val (j.isLt.trans_le near)
  unfold repairAt
  rw [h,solve_recovers,scatter_take E _ outside,sub_sub_cancel]

/-- Distinct words satisfying the 2t parity equations
must differ in more than 2t positions. -/
theorem separated_valid (a : valid P t y) (b : valid P t c) (h : apart (2*t) y c) :
    y = c := by
  have e := known_errors b h
  let E := differences y c
  have z : (fun j : Fin E.card => moment P y j.val) = 0 :=
    funext fun j => a _ (j.isLt.trans_le h)
  have sc : scatter E (0 : Block K E.card) = 0 := by
    funext i
    simp [scatter]
  unfold repairAt solve at e
  rw [z,Matrix.mulVec_zero,sc,sub_zero] at e
  exact e

/-- If two candidates satisfy the parity equations and
are at most t changes from the received word, they agree. -/
theorem unique_correction {u : Block K N}
    (a : valid P t y) (b : valid P t c) (e : apart t u y) (f : apart t u c) :
    y = c := separated_valid a b (apart_twice e f)

end
end Gacs.Paper.RS
