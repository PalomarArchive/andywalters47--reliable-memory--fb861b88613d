module

public import Gacs.Paper.S17.Relight.SupportBand

/-! §17.2. Trace a non-purging read backward and carry its contacts forward. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Support
variable {r : Rims j.s} {u : Time} {n : ℕ}


/-- Rearward order along the chosen service direction. -/
theorem pitches (x : ℤ) (turn : k < r.length) (small : n < delta) :
    near j.A (Seventeen.baseAt j.A x (r.behind k n)) (!r.rightward) =
      Seventeen.baseAt j.A x (r.behind k (n+1)) := by
  have staff := r.staffed turn
  cases dir : r.rightward
  · simp only [Rims.behind,dir,Bool.false_eq_true,ite_false,Bool.not_false]
    rw [forward_site,Nat.add_assoc]
  have side := (staff.1 dir).1
  have eq : r.addr k - n = r.addr k - (n+1)+1 := by omega
  simp only [Rims.behind,dir,ite_true,Bool.not_true]
  rw [eq,prior_site]

/-- In this orientation the measured rear contact is the physical
left-to-right held pair. -/
theorem measured (turn : k < r.length) (small : n < delta)
    (pair : rearRow j.A x r k n t) : j.heldPair x t (rearIndex r k n) := by
  obtain ⟨l,h,site,touch⟩ := pair
  unfold Gap15.neighborsAt at touch
  rw [site] at touch
  have staff := r.staffed turn
  cases dir : r.rightward
  · simp only [rearIndex,Rims.behind,dir,Bool.false_eq_true,ite_false,Bool.not_false] at l h touch ⊢
    rw [← Nat.add_assoc] at h touch
    exact ⟨l,h,touch⟩
  have side := (staff.1 dir).1
  have eq : r.addr k - n = r.addr k - (n+1)+1 := by omega
  simp only [rearIndex,Rims.behind,dir,ite_true,Bool.not_true] at l h touch ⊢
  rw [eq] at l touch
  exact ⟨h,l,Thirteen.swap _ _ _ touch⟩

/-- Keep 41 high dwells before the earliest observed contact and
two more per depth link still to be read. -/
def since (j : Stage p d) (a : Time) (n : ℕ) :=
  a+41*j.M.P.upper+((delta-n : ℕ):Time)*(2*j.M.P.upper)

theorem step_price (j : Stage p d) (a : Time) (small : n < delta) :
    since j a n = since j a (n+1) + 2*j.M.P.upper := by
  unfold since
  rw [show delta-n=delta-(n+1)+1 by omega,Nat.cast_succ,add_mul,one_mul]
  simp only [add_assoc]

def ReadDepth (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b t : Time) (k n : ℕ) :=
  let y := Seventeen.baseAt j.A x (r.behind k n)
  MemberRun j.A y a b ∧
    ∃ z ∈ Set.Icc (since j a n) t, delta-n < depthAt j.A y z (!r.rightward)

/-- The donor's depth trace uses only the already tested physical
row. A guard covers the clipped observation just before the call. -/
theorem inspect (test : FrontTests j.A x a b)
    (early : a ≤ u) (late : u ≤ b) : viewed j.A x u := by
  intro w wu near₀
  exact test.test x (.inl rfl) w (early.trans_lt (near₀.trans_le
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))) (wu.trans late)

end Support
end Stage

end
end Gacs.Paper.Frontier
