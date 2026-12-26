module

public import Gacs.Paper.Frontier.RelayIn

/-! §19.3. One old-input local vote, then the return to any address.
The last update on the path inward is two or more ages behind the
reading point. The same margin holds on the return. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve
variable {q i n t x y : ℕ} {τ : Type}

namespace Passage
variable (a : Passage q x y τ)
set_option maxHeartbeats 700000

theorem middle {v : τ} (big : 8 ≤ q) (atN : a.on (mid q) n v) (ready : 2*q+4 < n)
    (stop : n ≤ 347*q) : a.Triple (a.wire (mid q) v) := by
  have mq : mid q = (q+1)/2 := rfl
  have lq : left q = q/4 := rfl
  have rq : right q = (3*q+3)/4 := rfl
  have f : ¬2*mid q < q := by omega
  have g : 2*mid q < q+2 := by omega
  obtain ⟨w,h,near,wrote⟩ := a.previous (by omega : mid q < q) atN _ ready stop (by
    intro y low high
    simp only [gate,f,g,↓reduceIte,ite_eq_right (by omega : y ≠ 2*q+4),hold])
  obtain ⟨zL,aL,bL,cL⟩ := near false (fun _ => by omega) (by simp [here];omega)
  obtain ⟨zR,aR,bR,cR⟩ := near true (by simp) (by simp [here];omega)
  simp only [here,Bool.false_eq_true,↓reduceIte] at aL aR
  obtain ⟨l,hl,oldL⟩ := a.fromLeft big (by omega : left q ≤ mid q-1) (by omega) aL (by omega) (by omega)
  obtain ⟨r,hr,oldR⟩ := a.fromRight big (by omega : mid q < mid q+1) (by omega) aR (by omega) (by omega)
  refine ⟨l,w,r,hl,h,hr,?_⟩
  simpa only [gate,f,g,↓reduceIte,actBit,read,here,Bool.false_eq_true,oldL,oldR] using wrote

def returned (q i : ℕ) := if i < mid q then 6*q-2*i else if i = mid q then 2*q+4 else 4*q+2*i

theorem output {i n : ℕ} {v : τ} (big : 8 ≤ q) (inside : i < q)
    (atN : a.on i n v) (ready : returned q i < n) (stop : n ≤ 347*q) :
    a.Triple (a.wire i v) := by
  have mq : mid q = (q+1)/2 := rfl
  rcases lt_trichotomy i (mid q) with closer|cen|farther
  · have le : 2*i < q := by omega
    have lag : 6*q-2*i+2*i = 6*q := by omega
    simp only [returned,closer,↓reduceIte] at ready
    obtain ⟨w,_,near,wrote⟩ := a.previous inside atN _ ready stop (by
      intro y low high
      simp only [gate,le,↓reduceIte,ite_eq_right (by omega : y ≠ q+2*i),
        ite_eq_right (by omega : y+2*i ≠ 6*q),hold])
    have no : 6*q-2*i ≠ q+2*i := by omega
    simp only [gate,le,no,lag,↓reduceIte,actBit,read,here] at wrote
    obtain ⟨z,visit,lo,hi⟩ := near true (by simp) (by simp [here];omega)
    simp only [here,↓reduceIte] at visit
    rw [wrote]
    exact output big (by omega : i+1 < q) visit (by unfold returned;split_ifs <;> omega) (by omega)
  · subst i
    exact a.middle big atN (by simpa [returned] using ready) stop
  have off : ¬2*i < q := by omega
  have outside : ¬2*i < q+2 := by omega
  simp only [returned,ite_eq_right farther.not_gt,ite_eq_right farther.ne'] at ready
  obtain ⟨w,_,near,wrote⟩ := a.previous inside atN _ ready stop (by
    intro y low high
    simp only [gate,off,outside,↓reduceIte,ite_eq_right (by omega : y+2*i ≠ 3*q),
      ite_eq_right (by omega : y ≠ 4*q+2*i),hold])
  have no : 4*q+2*i+2*i ≠ 3*q := by omega
  simp only [gate,off,outside,no,↓reduceIte,actBit,read,here,Bool.false_eq_true] at wrote
  obtain ⟨z,visit,lo,hi⟩ := near false (fun _ => by omega) (by simp [here];omega)
  simp only [here,Bool.false_eq_true,↓reduceIte] at visit
  rw [wrote]
  exact output big (by omega : i-1 < q) visit (by unfold returned;split_ifs <;> omega) (by omega)
termination_by (mid q-i)+(i-mid q)
decreasing_by all_goals omega

end Passage
end Gacs.Paper.Uniform.Live.RelayVote
