module

public import Gacs.Paper.Gap15.ClockInwardStep

/-! G · §16.4 → §20.2. An early-age extension must lead back to a body member in at most two colony widths of inward steps. The chain goes through actual readings and births, allowing any number of earlier activations. -/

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

def depthTime (s : Level) (a : Time) (k : ℕ) :=
  paidPitch s (a+2*s.high) s.Q + ((k*267:ℕ):Time)*s.high

theorem depth_succ (s : Level) (a : Time) (k : ℕ) :
    depthTime s a (k+1) = depthTime s a k + 267*s.high := by
  simp only [depthTime,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  ring

theorem inside_radius (now : resident j.r j.h o ⟨x,v⟩) :
    radius j.r j.h ⟨x,v⟩ < 2*j.s.Q := by
  have d := j.span_of_resident now
  unfold usual at d
  unfold radius
  change ((headAt j.r j.h ⟨x,v⟩).addr.val - center j.s).natAbs < _
  unfold center
  omega

theorem inward_body (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : resident j.r j.h o ⟨x,v⟩) (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ n)
    (span : radius j.r j.h ⟨x,v⟩ < k) (cap : n+k ≤ Gap15.stopAt j.s)
    (lo : depthTime j.s a k ≤ v) (hi : v ≤ b) :
    ∃ t ∈ Set.Icc (paidPitch j.s (a+2*j.s.high) j.s.Q) v,
      ∃ y, resident j.r j.h o ⟨y,t⟩ ∧ (headAt j.r j.h ⟨y,t⟩).kind = .member ∧
        (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+k := by
  induction k generalizing n x v with
  | zero => omega
  | succ k ih =>
    rw [depth_succ] at lo
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact ⟨v,⟨le_self_add.trans (le_self_add.trans lo),le_rfl⟩,x,now,mem,by omega⟩
    obtain ⟨t,⟨l,r⟩,y,res,size,bound⟩ :=
      j.inward_step f dry ⟨now,mem,young⟩ (by omega) le_self_add hi lo
    obtain ⟨w,⟨wl,wr⟩,z,g,h,d⟩ :=
      ih res bound (by omega) (by omega) l (r.trans hi)
    exact ⟨w,⟨wl,wr.trans r⟩,z,g,h,by omega⟩

end Stage

end
end Gacs.Paper.Frontier
