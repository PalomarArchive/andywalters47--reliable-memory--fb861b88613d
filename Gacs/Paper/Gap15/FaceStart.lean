module

public import Gacs.Paper.Gap15.LinkLoss
public import Gacs.Paper.Frontier.Service
public import Gacs.Paper.S17.FirstClock

/-! G → §15.17. Locate the final unjoined segment inside the actual cleared area and recover the preceding read margins. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- Sufficient physical history for the last uninterrupted
exposure at a queried member. Both endpoints are included. -/
structure FaceStart (x : ℤ) (r : Bool) (a b t : Time) : Prop where
  enter : Entry j.A x (Gap15.near j.A x r) (freeFace j.A x r) a t b
  warm : 2*j.A.M.P.upper ≤ a
  long : a+4*j.A.M.P.upper < b
  bound : t ≤ a+splitDuration j.s
  tests : ∀ y, (y = x ∨ ∃ i, y = Gap15.near j.A x i) → ∀ u,
    a < u+j.A.M.P.upper → u ≤ t → tested j.A ⟨y,u⟩ ∧ guard j.M j.A.h y u true

/-- End the backward scan at the last change of either physical
letter, with enough earlier clean time to pay for two working
period bounds and the earlier read of the activating donor. -/
theorem last_interval (start : CoveredStart j.A o x t r) :
    ∃ b, j.FaceStart x r (t-splitDuration j.s) b t := by
  let a := t-splitDuration j.s
  have fit : a+splitDuration j.s = t := tsub_add_cancel_of_le (le_add_self.trans start.past)
  have room : 2*j.A.M.P.upper ≤ a :=
    le_of_add_le_add_right (start.past.trans_eq fit.symm)
  have tests (y) (d : y = x ∨ ∃ i, y = Gap15.near j.A x i) (u)
      (l : a < u+j.A.M.P.upper) (q : u ≤ t) :
      tested j.A ⟨y,u⟩ ∧ guard j.M j.A.h y u true := by
    have size : (j.A.M.B:ℤ) ≤ Locus.collar j.s := by
      change (j.s.B:ℤ) ≤ _
      unfold Locus.collar
      exact le_mul_of_one_le_left (by positivity) (by norm_cast)
    have edge : y ∈ Set.Icc (x-Locus.collar j.s) (x+Locus.collar j.s) := by
      rcases d with e|⟨i,e⟩
      · subst y; constructor <;> omega
      rw [e]
      cases i <;> simp [Gap15.near,Ten.shift] <;> omega
    exact start.around.testedAt room edge l (q.trans le_self_add)
  obtain ⟨b,k⟩ := start.lastFree j.ground j.writes rfl
  refine ⟨b,k,room,?_,fit.ge,tests⟩
  have pos := j.A.M.P.pos.trans_le j.A.M.P.ordered
  have f := freeChecks j.ground j.writes rfl
    (fun u d => (tests x (Or.inl rfl) u
      (k.after.trans_le (d.1.trans le_self_add)) d.2).2) k.run
  by_contra! l
  have slack : (4:Time)+((outCost+returnCost:ℕ):Time) < splitCharge := by
    exact_mod_cast (show 4+(outCost+returnCost) < splitCharge by decide)
  have u : a+4*j.s.high+((outCost+returnCost:ℕ):Time)*j.s.high < t := by
    rw [add_assoc,←add_mul,←fit]
    exact add_lt_add_right (mul_lt_mul_of_pos_right slack pos) _
  exact u.not_ge ((freeBound f).trans (add_le_add_left l _))

namespace FaceStart
variable {j}
theorem seen (e : j.FaceStart x r a b t) (v) (d : v ∈ Set.Icc a t) :
    viewed j.A x v := fun u l k => e.tests x (Or.inl rfl) u (d.1.trans_lt k) (l.trans d.2)

theorem ready (e : j.FaceStart x r a b t) (l : a+2*j.A.M.P.upper ≤ v) :
    FrontTests j.A x v t := by
  have h : 2*j.A.M.P.upper+2*j.A.M.P.upper = 4*j.A.M.P.upper := by ring
  have w : 3*j.A.M.P.upper ≤ 4*j.A.M.P.upper := by gcongr; norm_num
  refine ⟨w.trans (h.ge.trans ((add_le_add_left e.warm _).trans l)),?_⟩
  intro y d u k m
  have lt := l.trans_lt k
  rw [show u+3*j.A.M.P.upper = u+j.A.M.P.upper+2*j.A.M.P.upper by ring] at lt
  exact e.tests _ d _ (lt_of_add_lt_add_right lt) m

end FaceStart

end Stage
end
end Gacs.Paper.Frontier
