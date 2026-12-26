module

public import Gacs.Paper.Gap15.RimPrice

/-! §19.5. At the last reset one pitch is zero. The body alone then supplies a low, one-period row throughout the four dwells needed to place a capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)


include h
theorem firstFour (room : 400000000 ≤ j.s.plan.R) (date : v ∈ Set.Icc b t)
    (later : v+900000000004*j.s.high ≤ t)
    (all : ∀ u ∈ Set.Icc v t, ∀ i < j.s.Q, lowAt j o u i)
    (on : n < j.s.Q) (zero : atPitch j o v n = 0) :
    ∀ w ∈ Set.Icc v (v+900000000004*j.s.high), members j.r j.h o w ∧ lowRow j.r j.h o w := by
  have mem (w : Time) (l : v ≤ w) (r : w ≤ t) :=
    regular (h.alive _ ⟨date.1.trans l,r⟩).1 (.inr (all w ⟨l,r⟩))
  have q := wide_row j.s room
  have c : j.s.Q / 2 < j.s.Q := by omega
  have m := mem _ le_rfl date.2
  have near := pitch_distance (s:=j.s) (n:=j.s.Q/2) m.2.1 on _ c (by omega) (by omega)
  intro w d
  have endAt := d.2.trans later
  refine ⟨mem w d.1 endAt,?_⟩
  have age := j.body_drift (h.run _ c date.1 d.1 endAt) (n:=900000000004)
    (by simpa only [Nat.cast_ofNat] using d.2) (by
      intro a time
      have f := all a ⟨time.1,time.2.trans endAt⟩ _ c
      change (stateRow j.r j.h o a (j.s.Q/2)).age.val < j.s.U-1
      have big := headroom j.s
      unfold lowAt atPitch at f
      omega)
  change (stateRow j.r j.h o w (j.s.Q/2)).age.val ≤
    (stateRow j.r j.h o v (j.s.Q/2)).age.val + _ + _ at age
  change 4*(stateRow j.r j.h o w (j.s.Q/2)).age.val ≤ 3*j.s.Q
  unfold atPitch at zero
  omega

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

