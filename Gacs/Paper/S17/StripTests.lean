module

public import Gacs.Paper.S17.LocalWindow
public import Gacs.Paper.S17.ArmExtent

/-! G → F. Pay for the full 10.16 tests of every switch on the localized member ancestry, including three lower dwells after the final state. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus
variable {c : Controls r} {M : Ten.Rob L.S L.D}

/-- In addition to the four percent displacement, the test
uses the actual adjacent donor and its full I₁ neighborhood. -/
theorem strip_site {w : ℤ} (near : 25*|y-x| ≤ (s.next.B:ℤ))
    (side : |w-y| ≤ (s.B:ℤ)) (box : z ∈ Ten.I s.B w true) :
    100*|z-x| ≤ 9*(s.next.B:ℤ) := by
  have e : 210*s.B ≤ s.Q*s.B := Nat.mul_le_mul_right _ (stages s).1
  have k : (210:ℤ)*s.B ≤ (s.next.B:ℤ) := by rw [(limits s).1]; exact_mod_cast e
  rw [Ten.in_I] at box
  simp only [ite_true] at box
  rw [abs_le] at side
  have m := le_abs_self (y-x)
  have n := neg_le_abs (y-x)
  rcases le_total x z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega
  rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega

/-- Include the previous input and the whole guard in the
unhurt interval, with no extrapolation past the test endpoint. -/
theorem strip_time (length : b ≤ a+reachSpan s)
    (before : a < u+s.high) (after : u ≤ b)
    (low : u < t+4*s.high) (high : t ≤ u+3*s.high) :
    t ≤ b+3*s.high ∧ b < t+Gap15.attribSpan s := by
  refine ⟨high.trans (add_le_add_left after _),?_⟩
  have e := inside_full s
  have p := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,
    NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero] at p e before low length ⊢
  linarith

/-- Every switch and every recent adjacent issuance queried
by a localized backwards path has its actual tests. -/
theorem strip_test (m : M.L = L.L) (w : M.B = s.B)
    (hi : M.P.upper = s.high) (dry : deepPast s L h x b)
    (ready : 2*s.high ≤ a) (length : b ≤ a+reachSpan s)
    (near : 25*|y-x| ≤ (s.next.B:ℤ)) {site : ℤ} (side : |site-y| ≤ (s.B:ℤ))
    (old : a < u+s.high) (now : u ≤ b) :
    Fifteen.tested (scene r h c M) ⟨site,u⟩ ∧ Fourteen.guard M h site u true := by
  have g : Fourteen.guard M h site u true := by
    apply Fourteen.cover
    rintro t l e ⟨z,p,k⟩
    rw [w] at p
    rw [m] at k
    rw [hi] at l e
    exact dry z (strip_site near side p) t (strip_time length old now l e).1
      (strip_time length old now l e).2 k
  have long : M.P.upper < u := by
    rw [hi]
    rw [two_mul] at ready
    exact lt_of_add_lt_add_right (ready.trans_lt old)
  exact ⟨⟨fun _ small => (long.not_ge small).elim,fun _ => g⟩,g⟩

/-- All physical column premises are now supplied by the
protected core and timing. No activation history is assumed. -/
theorem strip_scan (m : M.L = L.L) (w : M.B = s.B)
    (lo : M.P.lower = s.low) (hi : M.P.upper = s.high)
    (g : Fifteen.Ground (scene r h c M)) (dry : deepPast s L h x b)
    (ready : 2*s.high ≤ a) (length : b ≤ a+reachSpan s)
    (y : ℤ) (near : 25*|y-x| ≤ (s.next.B:ℤ)) :
    Column (scene r h c M) y a b := by
  have l : s.high ≤ a := le_self_add.trans ((two_mul s.high).symm.le.trans ready)
  refine ⟨g,w,lo,hi,hi.le.trans l,?_,?_⟩
  · exact fun _ k _ => strip_test m w hi dry ready length near
      (by simp) (k.1.trans_le le_self_add) k.2
  intro j u k v p q
  change u < v+M.P.upper at q
  rw [hi] at q
  have side : |Gap15.near (scene r h c M) y j-y| ≤ (s.B:ℤ) := by
    change |Ten.shift y j M.B-y| ≤ _
    rw [w]
    cases j <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
  exact strip_test m w hi dry ready length near side (k.1.trans_lt q) (p.trans k.2)

end
end Gacs.Paper.Frontier
