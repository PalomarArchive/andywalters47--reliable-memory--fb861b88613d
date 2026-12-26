module

public import Gacs.Paper.S17.Thaw

/-! Lemma 17.2(4) in the discrete hierarchy. Two actual reads of
each shoulder site, in a short time window, come from the physical
dwell checks. The visits need not have the same dates across sites. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {x : ℤ} {a N H t : ℕ}

def visit (h : History ℤ S) (x : ℤ) (a t : ℕ) :=
  switch h x (↑(a+t+1:ℕ))

/-- The upper dwell condition forces a switch in the next H row
transitions if all H intervals are occupied and covered. -/
theorem frequent (r : IntervalChecks M h x a (↑(a+N:ℕ))) (d : discrete h)
    (q : M.P.upper = H) (m : t+H ≤ N) :
    ∃ u, t ≤ u ∧ u < t+H ∧ visit h x a u := by
  have p := M.P.pos.trans_le M.P.ordered
  rw [q] at p
  let b : Time := ↑(a+t+H:ℕ)
  have z : (a:Time)+M.P.upper ≤ b := by
    unfold b
    rw [q,← Nat.cast_add,Nat.cast_le]
    omega
  have e : b ≤ ↑(a+N:ℕ) := Nat.cast_le.mpr (by omega)
  have l : up M h x b :=
    fun k c f => r.occupied _ (le_of_add_le_add_right (z.trans f)) (c.trans e)
  have y : observed M h x b :=
    fun k c f => r.checks _ (le_of_add_le_add_right (z.trans f.le)) (c.trans e)
  obtain ⟨u,j,g,i⟩ := last_switch r.passed l y (le_add_self.trans z)
  obtain ⟨n,rfl⟩ := switches_integer d i
  change (n:Time) ≤ ↑(a+t+H:ℕ) at j
  change (↑(a+t+H:ℕ):Time) < n+M.P.upper at g
  rw [q,← Nat.cast_add,Nat.cast_lt] at g
  rw [Nat.cast_le] at j
  refine ⟨n-(a+1),by omega,by omega,?_⟩
  unfold visit
  rw [show a+(n-(a+1))+1 = n by omega]
  exact i

/-- With a fixed reaction site, choose two visits with no
intervening visit. The first is in the first H transitions. -/
theorem consecutive {hit : ℕ → Prop} (service : ∀ k, k+H ≤ N →
    ∃ y, k ≤ y ∧ y < k+H ∧ hit y) (h : t+2*H ≤ N) :
    ∃ a b, t ≤ a ∧ a < b ∧ b < t+2*H ∧ hit a ∧ hit b ∧
      ∀ u, a < u → u < b → ¬hit u := by
  obtain ⟨a,g,l,p⟩ := service t (by omega)
  have y : ∃ b, a < b ∧ b < t+2*H ∧ hit b := by
    obtain ⟨b,i,j,k⟩ := service (a+1) (by omega)
    exact ⟨b,i,by omega,k⟩
  obtain ⟨f,q,z⟩ := Nat.find_spec y
  refine ⟨a,_,g,f,q,p,z,?_⟩
  intro u i j k
  exact j.not_ge (Nat.find_min' y ⟨i,j.trans q,k⟩)

/-- A discrete row that is not a switch retains the actual old
letter, so its projected age and depth do not change either. -/
theorem no_visit (d : discrete h) (m : ¬visit h x a t) :
    h x ↑(a+t+1:ℕ) = h x ↑(a+t:ℕ) := by
  by_contra n
  apply m
  refine Or.inr ⟨_,?_,n⟩
  rw [Nat.cast_succ]
  simpa only [sample,atTime,hold_sample d] using predecessor (sample h) x (a+t)

end
end Gacs.Paper.Seventeen
