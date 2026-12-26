module

public import Gacs.Paper.Gap15.ClockUnpin

/-! §16.4. An interior computation uses only the member sites and one exterior pitch on each side to thaw its pins. This local guard does not control extension growth or global time to Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

def rim (o x : ℤ) :=
  ∃ k < j.s.Q, |x - Nineteen.place j.s o k| ≤ (j.s.B:ℤ)

def rimClear (o : ℤ) (a b : Time) :=
  ∀ x, j.rim o x → ∀ v, a+j.s.high < v → v ≤ b → guard j.M j.h x v true

theorem rim_self (on : k < j.s.Q) : j.rim o (Nineteen.place j.s o k) :=
  ⟨k,on,by simp⟩

theorem rim_side (on : k < j.s.Q) (side : Bool) :
    j.rim o (Ten.shift (Nineteen.place j.s o k) side j.M.B) := by
  refine ⟨k,on,?_⟩
  rw [show j.M.B = j.s.B from rfl]
  cases side <;> simp [Ten.shift]

theorem outer_rim (good : j.clearBand o a b) : j.rimClear o a b := by
  rintro x ⟨i,on,near⟩ v deep last
  apply Fourteen.cover
  rintro u lo hi ⟨z,loc,bad⟩
  have lb : a < u+3*j.s.high := by
    change v < u+4*j.s.high at lo
    rw [show u+4*j.s.high = u+3*j.s.high+j.s.high by ring] at lo
    exact lt_of_add_lt_add_right (deep.trans lo)
  refine good z ?_ _ lb (hi.trans (add_le_add_left last _)) bad
  rw [Ten.in_I] at loc
  simp only [ite_true,show j.M.B = j.s.B from rfl] at loc
  have q : (210:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
  have l : 0 ≤ (i:ℤ)*j.s.B := by positivity
  have h : (i:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  unfold reach
  unfold Nineteen.place at near
  rw [(limits j.s).1,Nat.cast_mul]
  rw [abs_le] at near
  omega

theorem rim_view (quiet : j.rimClear o a b) (inside : j.rim o x)
    (late : ¬j.fresh a t) (fin : t ≤ b) : Gap15.viewed j.A x t := by
  intro v vt near
  have deep : a+j.s.high < v := by
    change t < v+j.s.high at near
    have early : a+2*j.s.high < t := lt_of_not_ge late
    rw [two_mul,← add_assoc] at early
    exact lt_of_add_lt_add_right (early.trans near)
  have ok := quiet _ inside v deep (vt.trans fin)
  exact ⟨⟨fun _ h => False.elim ((le_add_self.trans_lt deep).not_ge h),
    fun _ => ok⟩,ok⟩

end Stage

end
end Gacs.Paper.Frontier

