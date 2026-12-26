module

public import Gacs.Paper.S17.ObservedBand

/-! G → F. An unmarked lower error inside W₀ belongs to an island covering every lower error in either nearby §16.1 spatial band over the same active dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- A point of I₀ and any tested point of a competing body
are less than five upper widths apart in either direction. -/
theorem common_space {w : ℤ} (on : w ∈ Ten.I s.next.B x false)
    (close : |y-x| < (s.next.B:ℤ)) (seen : Nineteen.tested s y z) :
    Restore.near (Ten.grip (s.next.B:ℤ)) w z := by
  have e : 210*s.B ≤ s.Q*s.B := Nat.mul_le_mul_right _ (stages s).1
  have k : (210:ℤ)*s.B ≤ (s.Q:ℤ)*s.B := by exact_mod_cast e
  have d := (limits s).2.1
  rw [Ten.in_I] at on
  simp only [Bool.false_eq_true,ite_false] at on
  rw [abs_lt] at close
  unfold Restore.near Ten.grip
  rw [(limits s).1,Nat.cast_mul] at on close ⊢
  unfold Nineteen.tested at seen
  rw [add_mul,add_mul,mul_assoc,mul_assoc] at seen
  omega

/-- The open lower endpoint of W₀ gives strict proximity
even for an observation at its closed upper endpoint. -/
theorem common_time (past : Ten.active s.next.high a u)
    (now : Ten.active s.next.high a t) :
    Ten.within (5*(s.next.high:ℝ)) (-(u:ℝ)) (-(t:ℝ)) := by
  obtain ⟨m,n⟩ := past
  obtain ⟨b,c⟩ := now
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,
    NNReal.coe_mul,NNReal.coe_ofNat] at m n b c
  constructor <;> linarith

/-- One lower error deleted with its whole island excludes any linked
surviving mark. This implication uses the full damage field,
including future observations. -/
theorem no_neighbor_mark {w : ℤ} (old : h w u ∈ L.L.bad)
    (cut : ¬marked s L h w u)
    (space : Restore.near (Ten.grip (s.next.B:ℤ)) w z)
    (dates : Ten.within (5*(s.next.high:ℝ)) (-(u:ℝ)) (-(t:ℝ))) :
    ¬marked s L h z t := by
  refine Ten.linkedDeletion _ _ _ _ _ ((Ten.damage_iff ..).mpr old) cut ⟨space,?_⟩
  change Ten.within (5*(Eleven.upper s.plan.R (s.n + 1) : ℝ)) (-(u:ℝ)) (-(t:ℝ))
  change Ten.within (5*((Eleven.upper s.plan.R (s.n + 1) : Time):ℝ)) (-(u:ℝ)) (-(t:ℝ)) at dates
  rw [NNReal.coe_natCast] at dates
  exact dates

/-- On an active direct test with any lower error, both
attribution bands of every overlap are free of upper marks. -/
theorem expands (clear : guarded r h x a false)
    (hit : ¬Ten.clear L.L s.next.B s.next.high h x a false)
    (close : |y-x| < (s.next.B:ℤ)) (seen : Nineteen.tested s y z)
    (during : Ten.active s.next.high a t) : ¬marked s L h z t := by
  by_contra survives'
  apply hit
  rintro u before ⟨w,inside,bad⟩
  have cut : ¬marked s L h w u := fun p =>
    clear u before ⟨w,inside,(marked_iff r h w u).mpr p⟩
  exact no_neighbor_mark bad cut (common_space inside close seen)
    (common_time before during) survives'

end
end Gacs.Paper.Frontier
