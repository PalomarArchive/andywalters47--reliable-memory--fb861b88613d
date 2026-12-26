module

public import Gacs.Paper.Gap15.ClockZeroNext

/-! G · §16.4 → §20.2. With each 810-dwell block, a surviving zero-age arm must be one pitch farther from its outer limit. The finite legal address range exhausts both arms after Q blocks. -/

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

def paidPitch (s : Level) (a : Time) (n : ℕ) := a + ((810*n:ℕ):Time)*s.high

theorem paid_succ (s : Level) (a : Time) (n : ℕ) :
    paidPitch s a (n+1) = paidPitch s a n + 810*s.high := by
  simp only [paidPitch,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  ring

theorem zero_position (now : j.zeroArm o x v) :
    ∃ d, arm j.s d (headAt j.r j.h ⟨x,v⟩).addr.val := by
  have law := j.legal_read x v
  obtain ⟨⟨live,g,_⟩,m,_⟩ := now
  cases k : (headAt j.r j.h ⟨x,v⟩).kind <;>
    simp [Twelve.legal,k,Kind.live] at g m law live
  · exact ⟨_,law.2.1⟩
  exact ⟨_,law.2⟩

theorem zero_span (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (size : n ≤ j.s.Q)
    (spent : paidPitch j.s (a+2*j.s.high) n ≤ v)
    (hi : v ≤ b) (now : j.zeroArm o x v) :
    -(j.s.Q:ℤ)+n ≤ (headAt j.r j.h ⟨x,v⟩).addr.val ∧
    (headAt j.r j.h ⟨x,v⟩).addr.val < 2*(j.s.Q:ℤ)-n := by
  induction n generalizing x v with
  | zero => simpa only [usual,Nat.cast_zero,add_zero,sub_zero] using j.span_of_resident now.1
  | succ n ih =>
    rw [paid_succ] at spent
    obtain ⟨d,out⟩ := j.zero_position now
    obtain ⟨t,⟨l,r⟩,step,addr⟩ :=
      j.zero_next f dry now out hi (le_self_add) spent
    have h := ih (by omega) l (r.trans hi) step
    rw [addr] at h
    cases d <;> simp only [arm,sign,Bool.false_eq_true,ite_false,ite_true] at out h <;> omega

theorem zero_clear (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (spent : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ v)
    (hi : v ≤ b) : j.armStart o v := by
  intro x live g addr m
  apply Nat.pos_of_ne_zero
  intro zero
  have now : j.zeroArm o x v := ⟨⟨live,g,addr⟩,m,zero⟩
  have h := j.zero_span f dry le_rfl spent hi now
  obtain ⟨d,out⟩ := j.zero_position now
  cases d <;> simp only [arm,Bool.false_eq_true,ite_false,ite_true] at out <;> omega


end Stage

end
end Gacs.Paper.Frontier
