module

public import Gacs.Paper.S17.Shoulder

/-! Lemma 17.2(4) used in §20. Consider two surviving
shoulders at contact. Heights are signed toward the defect, so that
the sum at the seam is the low height minus the high one. A step
needs no knowledge of the eventual joining time. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

def across (a b : Bank) (t : ℕ) := a.row t 0 + b.row t 0

def edgeOK (a b : Bank) (t : ℕ) := across a b t = -1 ∨ across a b t = 1

def apart (a b : Bank) (t : ℕ) :=
  across a b t ≤ -3 ∧ ∃ z : ℤ, across a b t = 2*z+1

def awake (a b : Bank) (t : ℕ) := ∀ v, v ≤ t → apart a b v

structure Rejoin (a b : Bank) (T N : ℕ) : Prop where
  first : apart a b 0
  left : ∀ t, t < N → awake a b t → ∀ i, i ≤ a.d →
    a.row (t+1) i = ripple (a.row t) a.d (a.serves t) i
  right : ∀ t, t < N → awake a b t → ∀ i, i ≤ b.d →
    b.row (t+1) i = ripple (b.row t) b.d (b.serves t) i
  fairness : awake a b N → ∀ t, t+T ≤ N → ∀ side ∈ ({a,b} : Set Bank),
    ∀ i, i < side.d → ∃ u, t ≤ u ∧ u < t+T ∧ side.serves u i = true

variable {a b : Bank} {T N t : ℕ}

/-- One signed move on each side cannot overshoot an inconsistent
edge without forming a legal one, even when service is simultaneous. -/
theorem next_seam (g : Rejoin a b T N) (p : t < N) (h : awake a b t) :
    apart a b (t+1) ∨ edgeOK a b (t+1) := by
  obtain ⟨m,z,e⟩ := h t le_rfl
  have i : ∀ (x : Bank), x = a ∨ x = b →
      x.row (t+1) 0 = x.row t 0 ∨ x.row (t+1) 0 = x.row t 0 + 2 := by
    rintro x (rfl|rfl)
    · rw [g.left t p h 0 (Nat.zero_le _)]
      unfold ripple
      split <;> simp
    · rw [g.right t p h 0 (Nat.zero_le _)]
      unfold ripple
      split <;> simp
  have l := i a (Or.inl rfl)
  have r := i b (Or.inr rfl)
  have d : across a b (t+1) = 2*z+1 ∨ across a b (t+1) = 2*(z+1)+1 ∨
      across a b (t+1) = 2*(z+2)+1 := by unfold across at e ⊢; omega
  by_cases v : across a b (t+1) ≤ -3
  · exact Or.inl ⟨v,d.elim (fun k => ⟨_,k⟩) (fun w =>
      w.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩))⟩
  right
  unfold edgeOK
  omega

/-- If the far ages admit any legal connecting path, the corrected
14.23 reaches an actual legal seam in at most two service intervals
per link on the longer shoulder. At that date all the old shoulder
links still hold. -/
theorem joined (g : Rejoin a b T N)
    (room : -1 ≤ a.row 0 a.d + a.d + (b.row 0 b.d + b.d))
    (sa : 2*a.d*T ≤ N) (sb : 2*b.d*T ≤ N) :
    ∃ t, t ≤ N ∧ edgeOK a b t ∧ slope (a.row t) a.d ∧ slope (b.row t) b.d := by
  have f : ∀ t, t ≤ N →
      (∃ v, v ≤ t ∧ edgeOK a b v ∧ slope (a.row v) a.d ∧ slope (b.row v) b.d) ∨
        (awake a b t ∧ slope (a.row t) a.d ∧ slope (b.row t) b.d) := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      refine ⟨?_,a.first,b.first⟩
      intro v p
      obtain rfl : v = 0 := by omega
      exact g.first
    | succ t ih =>
      intro p
      rcases ih (by omega) with ⟨v,q,y⟩|⟨u,l,r⟩
      · exact Or.inl ⟨v,by omega,y⟩
      have al : slope (a.row (t+1)) a.d := by
        intro i k
        rw [g.left t p u (i+1) k,g.left t p u i k.le]
        exact holds l i k
      have br : slope (b.row (t+1)) b.d := by
        intro i k
        rw [g.right t p u (i+1) k,g.right t p u i k.le]
        exact holds r i k
      rcases next_seam g p u with x|x
      · right
        refine ⟨?_,al,br⟩
        intro v m
        rcases eq_or_lt_of_le m with rfl|e
        · exact x
        exact u v (by omega)
      exact Or.inl ⟨t+1,le_rfl,x,al,br⟩
  rcases f N le_rfl with z|⟨k,_,_⟩
  · exact z
  have pa : Plays a T N := ⟨fun t p => g.left t p (fun v r =>
    k v (by omega)),fun t p => g.fairness k t p a (by simp)⟩
  have pb : Plays b T N := ⟨fun t p => g.right t p (fun v r =>
    k v (by omega)),fun t p => g.fairness k t p b (by simp)⟩
  have x := endpoint pa sa
  have y := endpoint pb sb
  have z := (k N le_rfl).1
  unfold across at z
  omega

end
end Gacs.Paper.Seventeen
