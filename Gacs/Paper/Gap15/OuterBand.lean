module

public import Gacs.Paper.Gap15.TwoBands

/-! G → F. Even one allowed damage island cannot hide a deep overlap of two late full rows. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- If a quarter of the two bodies overlaps, two interior
pitches of the later body have room for the entire displacement
allowance and have disjoint inspection neighborhoods. -/
theorem two_pitches (different : x ≠ y) (deep : 4*|y-x| ≤ 3*(s.next.B:ℤ)) :
    ∃ i < s.Q, ∃ k < s.Q, padded s x (Nineteen.place s y i) ∧
      padded s x (Nineteen.place s y k) ∧
      20*(s.next.B:ℤ) ≤ 100*|Nineteen.place s y k-Nineteen.place s y i| := by
  let d := s.Q/5+1
  let m := edgeWidth s
  have pos := (limits s).2.1
  have size : 4*(2*m+d+1) < s.Q ∧ 20*s.Q ≤ 100*d := margin_counts s
  have len : (4:ℤ)*(2*m+d+1)*(s.B:ℤ) < (s.Q:ℤ)*s.B := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_right size.1 pos
  have space : (20:ℤ)*s.Q*s.B ≤ 100*d*s.B := by exact_mod_cast Nat.mul_le_mul_right s.B size.2
  have shift : 0 ≤ (m:ℤ)*s.B := by positivity
  have dist : 0 ≤ (d:ℤ)*s.B := by positivity
  rw [(limits s).1,Nat.cast_mul,abs_eq_max_neg] at deep
  rw [(limits s).1,Nat.cast_mul]
  rw [mul_assoc,add_mul,add_mul,mul_assoc,one_mul] at len
  rw [mul_assoc,mul_assoc (100:ℤ)] at space
  rcases different.lt_or_gt with h|h
  · refine ⟨m,by omega,m+d,by omega,?_,?_,?_⟩
    · intro w hw
      change |w-(y+(m:ℤ)*s.B)| ≤ (m:ℤ)*s.B at hw
      rw [abs_le] at hw
      rw [(limits s).1,Nat.cast_mul]
      omega
    · intro w hw
      change |w-(y+((m+d:ℕ):ℤ)*s.B)| ≤ (m:ℤ)*s.B at hw
      rw [abs_le,Nat.cast_add,add_mul] at hw
      rw [(limits s).1,Nat.cast_mul]
      omega
    unfold Nineteen.place
    rw [Nat.cast_add,add_mul,abs_eq_max_neg]
    omega
  have w₁ : m+1 ≤ s.Q := by omega
  have w₂ : m+1+d ≤ s.Q := by omega
  refine ⟨s.Q-(m+1),by omega,s.Q-(m+1+d),by omega,?_,?_,?_⟩
  · intro w hw
    change |w-(y+((s.Q-(m+1):ℕ):ℤ)*s.B)| ≤ (m:ℤ)*s.B at hw
    rw [abs_le,Nat.cast_sub w₁,Nat.cast_add,Nat.cast_one,sub_mul,add_mul,one_mul] at hw
    rw [(limits s).1,Nat.cast_mul]
    omega
  · intro w hw
    change |w-(y+((s.Q-(m+1+d):ℕ):ℤ)*s.B)| ≤ (m:ℤ)*s.B at hw
    rw [abs_le,Nat.cast_sub w₂,Nat.cast_add,Nat.cast_add,Nat.cast_one,sub_mul,
      add_mul,add_mul,one_mul] at hw
    rw [(limits s).1,Nat.cast_mul]
    omega
  unfold Nineteen.place
  simp only [Nat.cast_sub w₁,Nat.cast_sub w₂,Nat.cast_add,Nat.cast_one,sub_mul,add_mul,one_mul,
    abs_eq_max_neg]
  omega

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- In the damaged case at least one of the two deep inspection
pitches is clean. Its actual member trajectory would have to
enter through an earlier occupied site. -/
theorem outer_overlap (fund : Gap15.funded j.s) (e : Overlap j.r j.h)
    (one : OneIsland e) (late : 4*j.s.high ≤ e.old) :
    3*(j.s.next.B:ℤ) < 4*|e.other-e.left| := by
  by_contra! deep
  obtain ⟨i,h,k,l,p₀,p₁,dist⟩ := two_pitches e.apart deep
  obtain ⟨z,beg,age,elapsed⟩ := before_pair late (e.before.trans_lt e.recent)
  have impossible {g} (on : g < j.s.Q) (pad : padded j.s e.left (Nineteen.place j.s e.other g))
      (dry : deepPast j.s j.L j.h (Nineteen.place j.s e.other g) e.later) : False := by
    obtain ⟨w,width,no⟩ := j.escapes fund on e.earlierRow.2.2 e.otherRow.2.2
      e.apart e.distance dry beg age e.order.le elapsed
    exact no (pad w width)
  exact (one.two_bands h l dist).elim (impossible h p₀) (impossible l p₁)

end Stage

end
end Gacs.Paper.Frontier
