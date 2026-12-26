module

public import Cont.Flavor

/-! **A germ at the last age holds five rows.** From one cell at the last age the line of siblings leads to both last addresses of the
germ. So 2700 Q upper dwells before that date all cells of the five rows around its centre are germ cells of it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N n m : ℕ}

theorem pt_near (j : Stage p d) (z k : ℤ) (dir : Bool) : Gap15.near j.A (pt j z k) dir = pt j z (k+Twelve.sign dir) := by
  unfold Gap15.near Ten.shift pt
  cases dir <;> simp [Twelve.sign,show j.A.M.B = j.s.B from rfl] <;> ring

/-- Along the germ in one direction. -/
theorem germ_track (sites : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N)
    (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N) (late : 2700*(j.s.Q*highN j.s) ≤ n)
    (on : seedAt j (pt j z k) (date a n)) (ad : rawAt j (pt j z k) (date a n) = k)
    (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1) (k0 : -2*(j.s.Q:ℤ) ≤ k) (kQ : k < 3*j.s.Q) (dir : Bool) (r : ℕ) (rQ : r ≤ 5*j.s.Q)
    (l0 : -2*(j.s.Q:ℤ) ≤ k+r*Twelve.sign dir) (lQ : k+r*Twelve.sign dir < 3*j.s.Q) :
    ∃ i, i ≤ n ∧ n ≤ i+533*(r*highN j.s) ∧ seedAt j (pt j z (k+r*Twelve.sign dir)) (date a i) ∧
      rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i) = k+r*Twelve.sign dir ∧
      j.s.U ≤ ageOf j (pt j z (k+r*Twelve.sign dir)) (date a i)+1+6*r := by
  have two := (stages j.s).1
  have H1 : 0 < highN j.s := (low_pos j.s).trans_le (low_high j.s)
  induction r with
  | zero => exact ⟨n,le_rfl,by omega,by simpa using on,by simpa using ad,by simpa using last⟩
  | succ r ih =>
    have b : -2*(j.s.Q:ℤ) ≤ k+r*Twelve.sign dir ∧ k+r*Twelve.sign dir < 3*j.s.Q := by
      cases dir <;> simp only [Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at l0 lQ ⊢ <;> push_cast at l0 lQ <;>
        constructor <;> omega
    obtain ⟨i,x,y,w,ra,g⟩ := ih (by omega) b.1 b.2
    have m1 := Nat.mul_le_mul_right (highN j.s) (show r+1 ≤ 5*j.s.Q by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at m1
    have H2 : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
    have opn : ¬shutAt j (pt j z (k+r*Twelve.sign dir)) (date a i) dir := by
      rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h w
      · rw [ra] at h
        cases dir <;> simp only [germEnd,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at h l0 lQ <;> push_cast at l0 lQ <;> omega
    have ar : arm j (pt j z (k+r*Twelve.sign dir)) (date a i) := by
      have w' : (j.A.F (j.A.h (pt j z (k+r*Twelve.sign dir)) (date a i))).kind = .germ := w
      unfold arm
      rw [w']
      exact ⟨⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,fun h => Kind.noConfusion h⟩
    obtain ⟨i',x',y',_,ra',kd',g'⟩ := (sites _ b.1 b.2).beyond (c := 6*r) short (x.trans nN) ar g (by omega) (by omega) opn
    have e : Gap15.near j.A (pt j z (k+r*Twelve.sign dir)) dir = pt j z (k+((r+1:ℕ):ℤ)*Twelve.sign dir) := by
      rw [pt_near]; congr 1; push_cast; ring
    rw [e] at ra' kd' g'
    refine ⟨i',by omega,?_,kd'.mp w,?_,by omega⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · rw [ra',ra]; push_cast; ring

/-- **The five rows of a germ at the last age.** -/
theorem germ_line (sites : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N)
    (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : seedAt j (pt j z k) (date a n)) (ad : rawAt j (pt j z k) (date a n) = k)
    (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1) (k0 : -2*(j.s.Q:ℤ) ≤ k) (kQ : k < 3*j.s.Q)
    (mn : m+2700*(j.s.Q*highN j.s) ≤ n) (l0 : -2*(j.s.Q:ℤ) ≤ l) (lQ : l < 3*j.s.Q) :
    seedAt j (pt j z l) (date a m) ∧ rawAt j (pt j z l) (date a m) = l := by
  obtain ⟨dir,r,rQ,e⟩ : ∃ (dir : Bool) (r : ℕ), r ≤ 5*j.s.Q ∧ l = k+r*Twelve.sign dir := by
    rcases le_total k l with h|h
    · exact ⟨true,(l-k).toNat,by omega,by simp only [Twelve.sign,ite_true]; omega⟩
    · exact ⟨false,(k-l).toNat,by omega,by simp only [Twelve.sign,Bool.false_eq_true,ite_false]; omega⟩
  have H1 : 0 < highN j.s := (low_pos j.s).trans_le (low_high j.s)
  obtain ⟨i,x,y,w,ra,g⟩ := germ_track sites short nN (by omega) on ad last k0 kQ dir r rQ (by omega) (by omega)
  rw [← e] at w ra g
  have m1 := Nat.mul_le_mul_right (highN j.s) rQ
  rw [Nat.mul_assoc] at m1
  have S := sites l l0 lQ
  have ar : arm j (pt j z l) (date a i) := by
    have w' : (j.A.F (j.A.h (pt j z l) (date a i))).kind = .germ := w
    unfold arm
    rw [w']
    exact ⟨⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,fun h => Kind.noConfusion h⟩
  have all := S.veteran short (x.trans nN) ar g (by omega)
  have mi : m ≤ i := by omega
  have ad' := (S.keeps mi (x.trans nN) fun q _ h => all q h).1
  have kd := S.kind_keep mi (x.trans nN) fun q _ h => all q h
  refine ⟨?_,?_⟩
  · unfold seedAt
    rw [kd]; exact w
  · exact Eq.trans ad' ra

end
end Gacs.Paper.SteadyBirth
