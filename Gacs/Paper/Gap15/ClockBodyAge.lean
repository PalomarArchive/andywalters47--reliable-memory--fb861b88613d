module

public import Gacs.Paper.Gap15.ClockBodyStep

/-! G · §§16.4–5 → §20.2. A single body reading after thaw bounds every later body reading from below up to one colony width. This includes an arbitrary real observation date between switches. -/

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

theorem monotone (on : k < j.s.Q) (late : EarlyStrip.margin j a ≤ t)
    (time : t ≤ v) (hi : v ≤ b) :
    (stateRow j.r j.h o t k).age.val ≤ (stateRow j.r j.h o v k).age.val := by
  let P := fun y : j.L.S => (stateRow j.r j.h o t k).age.val ≤ (j.r.state y).age.val
  let x := Nineteen.place j.s o k
  by_contra bad
  obtain ⟨m,l,h,sw,fail,seen⟩ := firstExit (P:=P) (x:=x)
    j.ground.regular.right j.ground.regular.finite time le_rfl bad
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt l) sw
  have same : j.h x (max w t) = j.h x w :=
    throughout j.ground.regular.right next (le_max_left _ _) (max_lt next.1 l)
  have past := seen _ (le_max_right _ _) (max_lt next.1 l)
  change P (j.h x (max w t)) at past
  rw [same] at past
  exact fail (le_trans past (s₀.older on (late.trans_lt l) (h.trans hi) stamp next))

theorem body_lower (late : EarlyStrip.margin j a ≤ t)
    (time : t ≤ v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩)
    (kind : (headAt j.r j.h ⟨x,v⟩).kind = .member) :
    (stateRow j.r j.h o t i).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val + j.s.Q := by
  obtain ⟨k,h,rfl⟩ := j.in_pitch now kind
  have on := Nat.lt_of_succ_lt s₀.inside.2
  have r := s₀.rows v ⟨le_self_add.trans (late.trans time),hi⟩
  exact (s₀.monotone on late time hi).trans
    (pitch_distance (s:=j.s) (i:=k) (n:=j.s.Q) r.2.1 h i on (by omega) (by omega))

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
