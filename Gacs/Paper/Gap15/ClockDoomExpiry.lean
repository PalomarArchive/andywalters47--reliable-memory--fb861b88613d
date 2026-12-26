module

public import Gacs.Paper.Gap15.ClockDoomWatch

/-! G · §16.4 → §20.2. A retiring centre cannot support either a continuing chain of observations through expiry or a fresh settled capture before expiry. The latter needs clearance only through that capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}



def supportedAt (j : Stage p e) (o : ℤ) (t : Time) :=
  ∃ z, z ≤ t ∧ t < z+Nineteen.lookback j.s ∧ candidate j.r j.h o z

theorem old_not_low (old : late (stateRow j.r j.h o a (j.s.Q/2)))
    (low : lowRow j.r j.h o a) : False := by
  have age : 4*j.s.Q ≤ j.s.U := le_add_self
  change j.s.U-2*j.s.Q < (stateRow j.r j.h o a (j.s.Q/2)).age.val at old
  change 4*(stateRow j.r j.h o a (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  omega

theorem incompatible (place : ℤ) (f : Gap15.funded j.s) (dry : j.rimClear place u b)
    (paid : u+2*j.s.high < a) (time : a ≤ b)
    (cover : expiry j.s a ≤ b → supportedAt j place (expiry j.s a))
    (low : b < expiry j.s a → settled j.r j.h place b)
    (row : members j.r j.h place a) (start : closedRow j place (atTime j.h a))
    (cold : coldRow j place a) : False := by
  rcases le_or_gt (expiry j.s a) b with full|short
  · obtain ⟨sweep,dryPitch⟩ := watch f dry paid full le_rfl row start cold
    obtain ⟨w,last,seen,stamp⟩ := cover full
    have later : a+j.s.high < w := lt_of_add_lt_add_right seen
    have place := (j.cohort_resident stamp.2.2 (half_in j.s)).2.2
    exact sweep.hole later.le last dryPitch
      ⟨sub_eq_iff_eq_add.mpr place,(stamp.2.2.2 _ (half_in j.s)).2⟩
  rcases le_or_gt (a+j.s.high) b with past|soon
  · obtain ⟨sweep,dryPitch⟩ := watch f dry paid le_rfl short.le row start cold
    have next := (low short _ le_rfl le_self_add).1
    exact sweep.hole past le_rfl dryPitch (own next (half_in j.s))
  have phase := own row (half_in j.s)
  exact old_not_low (j:=j) (o:=place) (a:=a) (start _ phase.1 phase.2).1
    (low short a time (soon.le.trans (add_le_add_right (by rw [two_mul];exact le_self_add) _))).2
end Doom

end Stage

end
end Gacs.Paper.Frontier
