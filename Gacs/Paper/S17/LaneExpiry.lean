module

public import Gacs.Paper.S20.Finish

/-! §20.2 → lower clock. The last physical row on the left of a switch. Keep the exact expiry alternative of §19.5. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof

/-- The lookback contains the observation itself. -/
theorem positive (s : Level) : 0 < (Nineteen.lookback s:Time) := by
  have z := (stages s).1
  have k : 0 < s.Q := by omega
  have l := (scales_pos s.plan.large s.n).2.2
  unfold Nineteen.lookback
  positivity

/-- On the held grid every strictly earlier candidate
is already available in the previous row. -/
theorem preceding (d : discrete h) (k : switch (decoded r h) x v)
    (l : switch (decoded r h) x u) (g : u < v) :
    ∃ n : ℕ, v = ((n+1:ℕ):Time) ∧ u ≤ n ∧
      ∀ z, z < v → candidate r h x z → z ≤ n := by
  obtain ⟨m,vm⟩ := switches_integer (decoded_grid r h d) k
  obtain ⟨i,ui⟩ := switches_integer (decoded_grid r h d) l
  cases m with
  | zero =>
    rw [vm,Nat.cast_zero] at g
    exact (g.not_ge zero_le).elim
  | succ n =>
    refine ⟨n,vm,?_,?_⟩
    · rw [ui,vm] at g
      rw [ui]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp g))
    intro z zv w
    obtain ⟨p,rfl⟩ := grid_candidate r h x d w
    rw [vm] at zv
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp zv))

/-- A final candidate remains valid up to the open end date.
Equality at that end is exactly expiration of the stored row. -/
def priorStamp (r : Reader s L U) (h : History ℤ L.S) (x : ℤ) (z v : Time) :=
  z < v ∧ v ≤ z+Nineteen.lookback s ∧ candidate r h x z ∧
    ∀ c, z < c → c < v → ¬candidate r h x c

theorem cutoff (d : discrete h) (k : switch (decoded r h) x v)
    (l : switch (decoded r h) x u) (g : u < v)
    (on : ∀ t ∈ Set.Ico u v, U.L.present (decoded r h x t)) :
    ∃ z, priorStamp r h x z v ∧
      Nineteen.storedAt r h x z ∧
      ∀ t ∈ Set.Ico (max z u) v, decoded r h x t = fromRow r h x z := by
  obtain ⟨n,vm,un,all⟩ := preceding d k l g
  have nv : (n:Time) < v := by rw [vm]; exact_mod_cast Nat.lt_succ_self n
  obtain ⟨z,m,a,eq⟩ := Nineteen.actual r h d (on n ⟨un,nv⟩)
  have zv := m.1.trans_lt nv
  have close : v ≤ z+Nineteen.lookback s := by
    obtain ⟨p,zp⟩ := grid_candidate r h x d m.2.2.1
    have w := m.2.1
    rw [zp,← Nat.cast_add] at w
    rw [zp,vm,← Nat.cast_add]
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp w))
  refine ⟨z,⟨zv,close,m.2.2.1,fun c f i w => m.2.2.2 _ f (all c i w) w⟩,a,?_⟩
  intro t p
  have state := (max_le_iff.mp p.1)
  obtain ⟨c,w,_,same⟩ := Nineteen.actual r h d (on t ⟨state.2,p.2⟩)
  have late : Nineteen.last r h x z t :=
    ⟨state.1,p.2.trans_le close,m.2.2.1,fun i f it g =>
      m.2.2.2 i f (all i (it.trans_lt p.2) g) g⟩
  rw [same,Nineteen.unique_last r h w late]

end DateProof

end
end Gacs.Paper.Frontier
