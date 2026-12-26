module

public import Gacs.Paper.Frontier.RelayGoal

/-! The two inward chains in §19.3. Read back from any observed
terminal to the actual tag at the corresponding quarter point.
There is no dependence on initial scratch or the speed of retries. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve
variable {q i n t x y : ℕ} {τ : Type}

namespace Passage
variable (a : Passage q x y τ)
set_option maxHeartbeats 650000

theorem fromLeft {i n : ℕ} {v : τ} (big : 8 ≤ q) (lo : left q ≤ i) (hi : i < mid q)
    (atN : a.on i n v) (fresh : q+2*i < n) (yet : n < 6*q-2*i) :
    ∃ l, a.on (left q) (q+2*left q) l ∧ a.wire i v = a.tag (left q) l := by
  have lq : left q = q/4 := rfl
  have mq : mid q = (q+1)/2 := rfl
  have side : 2*i < q := by omega
  obtain ⟨w,h,near,wrote⟩ := a.previous (by omega : i < q) atN _ fresh (by omega) (by
    intro y l r
    simp only [gate,side,↓reduceIte,ite_eq_right (by omega : y ≠ q+2*i),
      ite_eq_right (by omega : y+2*i ≠ 6*q),hold])
  by_cases base : i = left q
  · have le : 4*i ≤ q := by omega
    simp only [gate,side,↓reduceIte,le,actBit,read] at wrote
    subst i
    exact ⟨w,h,wrote⟩
  obtain ⟨z,visit,early,late⟩ := near false (fun _ => by omega) (by simp [here];omega)
  simp only [here,Bool.false_eq_true,↓reduceIte] at visit
  have wide : ¬4*i ≤ q := by omega
  simp only [gate,side,↓reduceIte,wide,actBit,read,here,Bool.false_eq_true] at wrote
  obtain ⟨l,p,k⟩ := fromLeft big (by omega : left q ≤ i-1) (by omega) visit (by omega) (by omega)
  exact ⟨l,p,wrote.trans k⟩
termination_by i
decreasing_by omega

theorem fromRight {i n : ℕ} {v : τ} (big : 8 ≤ q) (lo : mid q < i) (hi : i ≤ right q)
    (atN : a.on i n v) (fresh : 3*q-2*i < n) (yet : n < 4*q+2*i) :
    ∃ r, a.on (right q) (3*q-2*right q) r ∧ a.wire i v = a.tag (right q) r := by
  have rq : right q = (3*q+3)/4 := rfl
  have mq : mid q = (q+1)/2 := rfl
  have side : ¬2*i < q := by omega
  have later : ¬2*i < q+2 := by omega
  have age : 3*q-2*i+2*i = 3*q := by omega
  obtain ⟨w,h,near,wrote⟩ := a.previous (by omega : i < q) atN _ fresh (by omega) (by
    intro y l r
    simp only [gate,side,later,↓reduceIte,
      ite_eq_right (by omega : y+2*i ≠ 3*q),ite_eq_right (by omega : y ≠ 4*q+2*i),hold])
  by_cases base : i = right q
  · have le : 3*q ≤ 4*i := by omega
    simp only [gate,side,later,age,le,↓reduceIte,actBit,read] at wrote
    subst i
    exact ⟨w,h,wrote⟩
  obtain ⟨z,visit,early,late⟩ := near true (by simp) (by simp [here];omega)
  simp only [here,↓reduceIte] at visit
  have wide : ¬3*q ≤ 4*i := by omega
  simp only [gate,side,later,age,wide,↓reduceIte,actBit,read,here] at wrote
  obtain ⟨r,p,k⟩ := fromRight big (by omega : mid q < i+1) (by omega) visit (by omega) (by omega)
  exact ⟨r,p,wrote.trans k⟩
termination_by q-i
decreasing_by omega

end Passage
end Gacs.Paper.Uniform.Live.RelayVote
