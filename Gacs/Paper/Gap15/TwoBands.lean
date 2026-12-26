module

public import Gacs.Paper.Gap15.OneIsland

/-! G → F. Two distant inspection bands of the same stamp cannot both be damaged at the lower level. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

theorem test_margin (s : Level) (ix : i < s.Q)
    (inside : 100*|z-Nineteen.place s y i| ≤ 9*(s.next.B:ℤ)) :
    Nineteen.tested s y z := by
  have pos := (limits s).2.1
  have bound : (i:ℤ)*s.B ≤ (s.Q:ℤ)*s.B :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have lo : 0 ≤ (i:ℤ)*s.B := by positivity
  unfold Nineteen.place at inside
  rw [(limits s).1,Nat.cast_mul,abs_eq_max_neg] at inside
  unfold Nineteen.tested
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  omega

theorem OneIsland.two_bands {e : Overlap r h} (one : OneIsland e)
    (l : i < s.Q) (d : k < s.Q)
    (apart : 20*(s.next.B:ℤ) ≤ 100*|Nineteen.place s e.other k-Nineteen.place s e.other i|) :
    deepPast s L h (Nineteen.place s e.other i) e.later ∨
    deepPast s L h (Nineteen.place s e.other k) e.later := by
  by_contra! lack
  obtain ⟨m,n⟩ := lack
  unfold deepPast at m n
  push Not at m n
  obtain ⟨w,h₀,t,rw,vw,hw⟩ := m
  obtain ⟨z,h₁,u,rz,vz,hz⟩ := n
  have narrow := (one.close w t z u (Or.inr ⟨test_margin _ l h₀,rw,vw⟩) hw
    (Or.inr ⟨test_margin _ d h₁,rz,vz⟩) hz).1
  have bound : 44100*(s.B:ℤ) ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right s.B (reach_modulus s)
  unfold Restore.near at narrow
  rw [abs_eq_max_neg] at apart h₀ h₁
  omega

/-- A corridor supporting all possible predecessors of the
given pitch inside the first row. -/
def padded (s : Level) (x y : ℤ) :=
  ∀ w, |w-y| ≤ (edgeWidth s:ℤ)*s.B → x ≤ w ∧ w < x+s.next.B

theorem margin_counts (s : Level) :
    4*(2*edgeWidth s+(s.Q/5+1)+1) < s.Q ∧ 20*s.Q ≤ 100*(s.Q/5+1) := by
  have := reach_modulus s
  unfold edgeWidth
  rw [show healSpan = 43 by decide]
  omega

end
end Gacs.Paper.Frontier
