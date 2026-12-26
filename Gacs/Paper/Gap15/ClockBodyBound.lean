module

public import Gacs.Paper.Gap15.ClockBodyAge

/-! G · §§16.4–5 → §20.2. Beyond an inward sweep, the age of every resident is bounded from below by one interior reading after thaw, less the shrink reserve and two widths. The high-age case pays the shrink reserve directly. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}

namespace BodyStrip
variable {j : Stage p e} (s₀ : j.BodyStrip o a b i)

include s₀

theorem lower (late : EarlyStrip.margin j a ≤ t)
    (edge : t ≤ paidPitch j.s (a+2*j.s.high) j.s.Q)
    (lo : depthTime j.s a (2*j.s.Q) ≤ v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) :
    (stateRow j.r j.h o t i).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val +
      (Gap15.shrinkAges+2)*j.s.Q := by
  by_cases young : (headAt j.r j.h ⟨x,v⟩).age.val + 2*j.s.Q ≤ Gap15.stopAt j.s
  · obtain ⟨m,⟨l,r⟩,y,res,kind,age'⟩ := j.inward_body s₀.fund s₀.dry now le_rfl
      (j.inside_radius now) young lo hi
    have e := s₀.body_lower late (edge.trans l) (r.trans hi) res kind
    unfold Gap15.shrinkAges
    omega
  have cap : (stateRow j.r j.h o t i).age.val < j.s.U :=
    (stateRow j.r j.h o t i).age.isLt
  unfold Gap15.stopAt at young
  rw [Nat.add_mul]
  omega

theorem margin_lower (lo : depthTime j.s a (2*j.s.Q) ≤ v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) :
    (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val ≤
      (headAt j.r j.h ⟨x,v⟩).age.val + (Gap15.shrinkAges+2)*j.s.Q := by
  refine s₀.lower le_rfl ?_ lo hi now
  have size := (stages j.s).1
  unfold EarlyStrip.margin paidPitch
  rw [add_assoc,← add_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show 2820 ≤ 2+810*j.s.Q by omega)

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
