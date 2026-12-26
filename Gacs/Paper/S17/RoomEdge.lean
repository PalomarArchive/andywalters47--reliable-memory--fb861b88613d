module

public import Gacs.Paper.S17.LineEdge
public import Gacs.Paper.S17.StripTests

/-! G → 16.1. Embed the entire §15.16 exit collar and its input tests in the actually protected strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus

/-- Even at the smallest bottom scale the actual modulus
reserves more than twice the required collar. -/
theorem reach_modulus (s : Level) : 44100 ≤ s.Q := by
  have r := s.plan.large
  have dv : 210 ∣ s.plan.R := dvd_trans (dvd_mul_right _ _) s.plan.aligned
  have bound := Nat.le_of_dvd (by omega : 0 < s.plan.R) dv
  exact (Nat.pow_le_pow_left bound 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ s.n+2))

/-- Nine percent of a body covers the traceback and the entire
§15.16 search at its endpoint, including the extra offset tests. -/
theorem room_pos (near : 25*|y-x| ≤ (s.next.B:ℤ))
    (lo : 10*(y-Locus.collar s)-31*s.B ≤ 10*z) (hi : 10*z < 10*(y+Locus.collar s)+41*s.B) :
    100*|z-x| ≤ 9*(s.next.B:ℤ) := by
  have cost : (44100:ℤ)*s.B ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right s.B (reach_modulus s)
  have h : Locus.collar s = (989:ℤ)*s.B := by
    unfold Locus.collar
    rw [show Gap15.radius+healSpan+10 = 989 by decide]
    norm_num
  rw [h] at lo hi
  have ll := neg_le_abs (y-x)
  have rr := le_abs_self (y-x)
  rcases le_total x z with k|k
  · rw [abs_of_nonneg (sub_nonneg.mpr k)]; omega
  rw [abs_of_nonpos (sub_nonpos.mpr k)]; omega

/-- The clocks at and preceding the exposed edge and the
whole subsequent physical search use only undamaged letters. -/
theorem room_edge {M : Ten.Rob L.S L.D} {c : Controls r}
    (m : M.L = L.L) (w : M.B = s.B) (hi : M.P.upper = s.high)
    (dry : deepPast s L h x b) (length : b ≤ a+reachSpan s)
    (start : a ≤ v) (finish : t+Gap15.splitDuration s ≤ b)
    (near : 25*|y-x| ≤ (s.next.B:ℤ)) :
    Gap15.clearArea (scene r h c M) (y-Locus.collar s) (y+Locus.collar s) v (t+Gap15.splitDuration s) := by
  intro z u l k start' done
  change 10*(y-Locus.collar s)-31*M.B ≤ 10*z at l
  change 10*z < 10*(y+Locus.collar s)+41*M.B at k
  change v < u+5*M.P.upper at start'
  change u ≤ t+Gap15.splitDuration s+3*M.P.upper at done
  rw [hi] at start' done
  rw [w] at l k
  change h z u ∉ M.L.bad
  rw [m]
  apply dry z (room_pos near l k) u (done.trans (add_le_add_left finish _))
  have e := inside_full s
  have p := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,
    NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero] at p e length start' start ⊢
  linarith

end
end Gacs.Paper.Frontier
