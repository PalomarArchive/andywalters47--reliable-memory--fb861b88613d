module

public import Mine.LipCount
public import Gacs.Paper.S17.DepthTrace

/-! Lemma 17.2(1). Stored support of more than n means n links on that side, the i-th one seen
less than 2(i+1) upper dwells earlier. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section
open Fifteen (Scene Ground atCell)
open Gap15 (viewed near)
variable {s : Level} {S D : Type} {A : Scene s S D} {t : Time} {j : Bool} {n : ℕ} {c : ℕ → ℤ}

theorem depth_ray (q : Ground A) (w : liveWatch A) (line : ∀ i < n, near A (c i) j = c (i+1))
    (view : ∀ i < n, ∀ u ≤ t, t < u+((2*n:ℕ):Time)*A.M.P.upper → viewed A (c i) u)
    (late : ((2*n+1:ℕ):Time)*A.M.P.upper ≤ t)
    (live : (atCell A ⟨c 0,t⟩).kind.live) (deep : n < depthAt A (c 0) t j) :
    ∀ i < n, ∃ u < t, t < u+((2*(i+1):ℕ):Time)*A.M.P.upper ∧
      siblings (atCell A ⟨c i,u⟩) (atCell A ⟨c (i+1),u⟩) j ∧
      n-(i+1) < depthAt A (c (i+1)) u j := by
  have one (i : ℕ) (hi : i < n) (v : Time) (vt : v ≤ t)
      (near₀ : t < v+((2*i:ℕ):Time)*A.M.P.upper ∨ v = t)
      (alive : (atCell A ⟨c i,v⟩).kind.live) (more : n-i < depthAt A (c i) v j) :
      ∃ u < t, t < u+((2*(i+1):ℕ):Time)*A.M.P.upper ∧
        siblings (atCell A ⟨c i,u⟩) (atCell A ⟨c (i+1),u⟩) j ∧
        n-(i+1) < depthAt A (c (i+1)) u j := by
    have pos : 0 < A.M.P.upper := A.M.P.pos.trans_le A.M.P.ordered
    have grow : ((2*i:ℕ):Time)*A.M.P.upper+2*A.M.P.upper = ((2*(i+1):ℕ):Time)*A.M.P.upper := by
      push_cast; ring
    have back : t ≤ v+((2*i:ℕ):Time)*A.M.P.upper := by
      rcases near₀ with h|h
      · exact h.le
      rw [h]; exact le_self_add
    have small : ((2*i:ℕ):Time)*A.M.P.upper+A.M.P.upper ≤ ((2*n+1:ℕ):Time)*A.M.P.upper := by
      rw [←add_one_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (by omega : 2*i+1 ≤ 2*n+1)
    have warm : A.M.P.upper ≤ v := by
      have h := (small.trans late).trans back
      rw [add_comm v] at h
      exact le_of_add_le_add_left h
    have seen : viewed A (c i) v := by
      refine view i hi v vt (back.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right ?_ pos) _))
      exact_mod_cast (by omega : 2*i < 2*n)
    obtain ⟨u,uv,vu,d,sib,_⟩ := depth_step (j:=j) (n:=n-(i+1)) q w seen alive warm (by omega)
    rw [line i hi] at d sib
    refine ⟨u,uv.trans_le vt,?_,sib,d⟩
    rw [←grow]
    calc t ≤ v+((2*i:ℕ):Time)*A.M.P.upper := back
      _ < u+2*A.M.P.upper+((2*i:ℕ):Time)*A.M.P.upper := add_lt_add_left vu _
      _ = _ := by ring
  intro i
  induction i with
  | zero => exact fun h => one 0 h t le_rfl (.inr rfl) live (by simpa using deep)
  | succ i ih =>
    intro h
    obtain ⟨u,ut,tu,sib,d⟩ := ih (Nat.lt_of_succ_lt h)
    exact one (i+1) h u ut.le (.inl tu) sib.2.1 d
end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.depth_ray
