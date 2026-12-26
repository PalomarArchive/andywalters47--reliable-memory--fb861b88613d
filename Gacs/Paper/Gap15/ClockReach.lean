module

public import Gacs.Paper.Gap15.ClockForward

/-! G · §16.4 → §20.2. Bound every earlier clock read, including growth and channel cells, inside the original 1.1-to-2.1 band. For a clear strip this supplies the full guard, including its backward and forward time margins. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def reach (o z : ℤ) :=
  10*o-11*(j.s.next.B:ℤ) ≤ 10*z ∧ 10*z < 10*o+21*(j.s.next.B:ℤ)

def clearBand (o : ℤ) (a b : Time) :=
  ∀ z, j.reach o z → ∀ t, a < t+3*j.s.high → t ≤ b+3*j.s.high → j.h z t ∉ j.L.L.bad

theorem legal_read (x : ℤ) (t : Time) :
    Twelve.legal (headAt j.r j.h ⟨x,t⟩).toHead :=
  Control.legal_actor (j.cell (j.h x t))

theorem span_of_resident (now : resident j.r j.h o ⟨x,t⟩) :
    usual j.s (headAt j.r j.h ⟨x,t⟩).addr.val := by
  have e := j.legal_read x t
  have g := now.1
  have m := now.2.1
  cases k : (headAt j.r j.h ⟨x,t⟩).kind <;>
    simp [Twelve.legal,k,Kind.live] at g m e
  · exact e.1
  · exact e.1
  unfold usual
  change innerAddr j.s (headAt j.r j.h ⟨x,t⟩).addr.val at e
  unfold innerAddr at e
  omega

theorem within_arm (now : resident j.r j.h o ⟨x,t⟩) (loc : z ∈ Ten.I j.M.B x true) :
    j.reach o z := by
  have hn := Ten.in_I.mp loc
  change 10*x-31*(j.s.B:ℤ) ≤ 10*z ∧ 10*z < 10*x+41*(j.s.B:ℤ) at hn
  obtain ⟨l,r⟩ := j.span_of_resident now
  have B : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have lo := mul_le_mul_of_nonneg_right l B.le
  have hi := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt r) B.le
  have q : (31:ℤ)*j.s.B ≤ j.s.Q*(j.s.B:ℤ) :=
    mul_le_mul_of_nonneg_right (by have := (stages j.s).1;omega) B.le
  have eq : x = o+(headAt j.r j.h ⟨x,t⟩).addr.val*j.s.B := now.2.2
  unfold reach
  rw [(limits j.s).1,Nat.cast_mul]
  constructor <;> linarith only [lo,hi,q,eq,hn,B]

theorem clear_view (good : j.clearBand o a b) : j.watched o a b := by
  intro x t late fin now v vt near
  have deep : a+j.s.high < v := by
    change t < v+j.s.high at near
    have early : a+2*j.s.high < t := lt_of_not_ge late
    rw [two_mul,← add_assoc] at early
    exact lt_of_add_lt_add_right (early.trans near)
  have ok : Fourteen.guard j.M j.h x v true := by
    apply Fourteen.cover
    rintro w lo hi ⟨z,loc,bad⟩
    have lb : a < w+3*j.s.high := by
      change v < w+4*j.s.high at lo
      rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at lo
      exact lt_of_add_lt_add_right (deep.trans lo)
    exact good z (j.within_arm now loc) w lb (hi.trans (add_le_add_left (vt.trans fin) _)) bad
  exact ⟨⟨fun _ h => False.elim ((le_add_self.trans_lt deep).not_ge h),
    fun _ => ok⟩,ok⟩

end Stage

end
end Gacs.Paper.Frontier
