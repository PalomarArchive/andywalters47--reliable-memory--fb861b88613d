module

public import Gacs.Paper.S19.Stamp

/-! Consumer F, upper regularity in the
§20 computation step. Separation of
concurrent snapshots comes from the lower
body spacing and addresses. Distinct-time
handover is left to the colony trace. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x y : ℤ} {v t : Time}

/-- Two full member colonies in the
same regular row have disjoint upper
bodies, even for unaligned observations. -/
theorem separate_members (d : Regular L.L.vacancy s.B h)
    (a : cohort r h x v) (e : cohort r h y v) (l : x < y) :
    x+(s.next.B:ℤ) ≤ y := by
  by_contra! k
  rw [(limits s).1,Nat.cast_mul] at k
  obtain ⟨i,j,g,p⟩ := locate (X := s.Q) (limits s).2.1 l.le k
  have q : 0 < s.Q := by have := (stages s).1; omega
  have a₀ := (a.2 i j).1
  have e₀ := (e.2 0 q).1
  have j₀ : place s y 0 = y := by simp [place]
  rw [j₀] at e₀
  have b₀ : place s x i = y := by
    by_contra z
    exact p.not_ge (d.legal v _ _ a₀ e₀ (lt_of_le_of_ne g z))
  have a₁ := a.1.2 i j
  have e₁ := e.1.2 0 q
  rw [stateRow,b₀] at a₁
  rw [stateRow,j₀] at e₁
  have i₀ : i = 0 := by omega
  simp [place,i₀] at b₀
  exact l.ne b₀

/-- The direct guard suffices for all central snapshots made
in §20. This keeps exactly the lookback before the first possible
date and ends at the last permitted pair or birth date. -/
def observed (x : ℤ) (u : Time) :=
  ∃ a, Ten.clear A.L s.next.B s.next.high (decoded r h) x a false ∧
    a < u+lookback s ∧ u ≤ a+2*s.next.high

def handover :=
  ∀ x y, x ≠ y → |y-x| < (s.next.B:ℤ) →
    ∀ v t a : Time, v < t → t ≤ a → a < v+lookback s →
      ¬marked s L h x a → ¬marked s L h y a →
      candidate r h x v → candidate r h y t →
      A.L.present (fromRow r h x v) → A.L.present (fromRow r h y t) →
      (observed r h x a ∨ observed r h y a) →
      ∃ z, v < z ∧ z ≤ a ∧ candidate r h x z

/-- At a guarded observation point the physical handover evidence
prevents any competing raw origin from erasing the current reading.
A collision at equal timestamps is already excluded by address. -/
theorem transparent (d : discrete h) (p : Regular L.L.vacancy s.B h)
    (k : handover r h) (watch : observed r h x t) : unobstructed r h x t := by
  rintro e ⟨y,ne,small,f⟩
  change A.L.present (proposal r h y t) at f
  obtain ⟨v,i,_,a₁⟩ := proposal_actual r h d e
  obtain ⟨u,j,_,a₂⟩ := proposal_actual r h d f
  have z := mt (proposal_marked r h x t).mpr (fun c => e (A.L.holes c))
  have z' := mt (proposal_marked r h y t).mpr (fun c => f (A.L.holes c))
  rw [a₁] at e
  rw [a₂] at f
  rcases lt_trichotomy v u with l|l|l
  · obtain ⟨c,g₁,g₂,g₃⟩ := k x y ne.symm small v u t l j.1 i.2.1 z z'
      i.2.2.1 j.2.2.1 e f (Or.inl watch)
    exact i.2.2.2 c g₁ g₂ g₃
  · subst v
    rw [abs_lt] at small
    rcases lt_or_gt_of_ne ne with b|b
    · have := separate_members r h p j.2.2.1.2.2 i.2.2.1.2.2 b
      omega
    have := separate_members r h p i.2.2.1.2.2 j.2.2.1.2.2 b
    omega
  · obtain ⟨c,g₁,g₂,g₃⟩ := k y x ne (by rw [abs_sub_comm]; exact small) u v t l i.1 j.2.1 z' z
      j.2.2.1 i.2.2.1 f e (Or.inr watch)
    exact j.2.2.2 c g₁ g₂ g₃

/-- The §4.16 check gives regularity even on histories outside
all work windows. It does not require an attribution hypothesis. -/
theorem regular (d : discrete h) :
    Regular A.L.vacancy s.next.B (decoded r h) := by
  have g := decoded_grid r h d
  refine ⟨?_,right_discrete g,finite_discrete g⟩
  intro a x y e f le
  by_contra! short
  exact (survives e).2 ⟨y,le.ne',by rw [abs_lt]; omega,(survives f).1⟩

end
end Gacs.Paper.Nineteen
