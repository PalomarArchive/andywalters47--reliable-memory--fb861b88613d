module

public import Gacs.Paper.Uniform.LiveParityAddress

/-! §19.3. Both halves' physical check addresses invert to
the intended source and check number. This explicitly covers
the two different bands and excludes a write by the other half. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Layout
variable {P A H N z : ℕ} {side : Bool}

theorem flip (side : Bool) (h : i < H) :
    Stripes.half H side (Stripes.half H side i) = i ∧
    H ≤ Stripes.half H (!side) (Stripes.half H side i) ∧
    Stripes.half H side i < 2*H := by
  cases side <;> simp only [Stripes.half,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false,true_and] <;> omega

theorem high (p : 2 ≤ P) (l : j < P) (e : z < 8)
    (long : 8*P ≤ n) (len : H = n*(54*P))
    (u : k < 54*P) (s : Bool) (a : ℕ) :
    let i := checkAt P a H s j z k
    (a ≤ i ∧ i < a+4*H) ∧ offset a H s i < H ∧ H ≤ offset a H (!s) i ∧
      label P a H s i = 8*j+z ∧ bit P a H s i = k := by
  intro i
  let g := 8*j+z
  let v := Stripes.check P g k
  let x := Stripes.half H (!s) v
  have small : g < 8*P := by unfold g;omega
  have bound : v < H := by
    apply (Stripes.check_place p g u).2.trans_le
    rw [len,← Stripes.total P n long]
    exact Stripes.monotone p (show g+1 ≤ n+8 by omega)
  obtain ⟨eq,other,inside⟩ := flip (!s) bound
  have m : i-a = 2*H*(k%2)+x := by
    change a+2*H*(k%2)+x-a=_
    rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  have mod : (i-a)%(2*H) = x := by
    rw [m,Nat.mul_add_mod,Nat.mod_eq_of_lt inside]
  have div : (i-a)/(2*H) = k%2 := by
    rw [m,Nat.mul_add_div (by omega),Nat.div_eq_of_lt inside,Nat.add_zero]
  have at_s : offset a H s i = v := by rw [offset,mod];exact eq
  have away : H ≤ offset a H (!s) i := by rw [offset,mod];exact other
  obtain ⟨pos,limit⟩ := placement p small u
  refine ⟨?_,at_s.trans_lt bound,away,?_,?_⟩
  · have r : 2*H*(k%2) ≤ 2*H := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*H) (show k%2 ≤ 1 by omega)
    have hi : x < 2*H := inside
    have lo : a ≤ i := by unfold i checkAt;omega
    omega
  · rw [label,at_s,show v=pitch P*g+k/2 from pos,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt limit,Nat.add_zero]
  rw [bit,at_s,show v=pitch P*g+k/2 from pos,Nat.mul_add_mod,Nat.mod_eq_of_lt limit,div]
  omega

theorem directed (p : 2 ≤ P) (l : j < P) (e : z < 8)
    (long : 8*P ≤ n) (len : H = n*(54*P))
    (u : k < 54*P) (room : A+P*(2*H) ≤ N) (s : Bool) :
    let i := checkAt P A H s j z k
    i < N ∧ target P (54*P) A H s i = z ∧
      transport P (54*P) A H s i = j*(54*P)+k ∧
      target P (54*P) A H (!s) i = 8 := by
  intro i
  obtain ⟨q,r,b,c,d⟩ := high p l e long len u s A
  have m := Nat.mul_le_mul_right (2*H) p
  refine ⟨by unfold i;omega,?_,?_,?_⟩
  · unfold i
    rw [target,ite_eq_left ⟨q.1,q.2,r,by omega,by omega⟩,c,Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  · unfold i
    rw [transport,c,d,Nat.mul_add_div (by decide),Nat.div_eq_of_lt e,Nat.add_zero]
  · unfold i
    rw [target,ite_eq_right (fun h => b.not_gt h.2.2.1)]

end Layout


end
end Gacs.Paper.Uniform.Live.Parity

