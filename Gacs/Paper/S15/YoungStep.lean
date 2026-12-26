module

public import Gacs.Paper.S15.Cut

/-! Trace an actual germ on a path in
the forward reading as on p.154. Preserve
the first potential exception at age zero. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D) {p q : Event}

def routeStep (i j : Event) := rowStep A i j ∨ sideways A i j

def germFinish :=
  ∀ w z, liveChange A w z → (A.F w).kind = .germ →
    (A.F z).kind ≠ .germ → (A.F w).age.val = s.U-1

def underflow (i j : Event) :=
  (atCell A i).kind = .germ ∧ reverseCut (ageAt A i) (ageAt A j) ∧
  ((sideways A i j ∧ ahead (atCell A i) (atCell A j)) ∨
   (tall A i j ∧ ∃ u d k, (u : Ten.Input (Cell s)).center = atCell A i ∧
    syncRequest u d k ∧ toNeighbor u k < 0 ∧ (atCell A j).age = (healSync u d).age))

/-- On a current sibling link leaving a
germ before the last age, either the germ
continues with age at most one higher, or
this is the specific outward reversed cut. -/
theorem germ_side (h : sideways A p q) (i : (atCell A p).kind = .germ)
    (k : (atCell A p).age.val < s.U-1) :
    ((atCell A q).kind = .germ ∧ (atCell A q).age.val ≤ (atCell A p).age.val+1) ∨
      underflow A p q := by
  obtain ⟨j,_,e,_⟩ := h.2
  rcases e.2.2.1 with d|d
  · have b := d.2.2.1.mp i
    have m := d.1
    simp only [common,layer] at m
    exact Or.inl ⟨b,by omega⟩
  rcases d.2 with ⟨a,l,r⟩|⟨_,_,a⟩
  · exact Or.inr ⟨i,⟨l,r⟩,Or.inl ⟨h,a⟩⟩
  exact False.elim (k.ne a)

/-- A same-site live change uses the
age writers and the explicit germ clause
of Finish. No disallowance of negative
synchronization has been built in. -/
theorem germ_vertical (g : Grid A) (v : cleanStep A)
    (r : ageTable A) (f : germFinish A) (h : rowStep A p q)
    (t : tall A p q) (i : (atCell A p).kind = .germ)
    (k : (atCell A p).age.val < s.U-1) :
    ((atCell A q).kind = .germ ∧ (atCell A q).age.val ≤ (atCell A p).age.val+1) ∨
      underflow A p q := by
  have e := actual_age A g v h t
  have z : (atCell A q).kind = .germ := by
    by_contra b
    exact k.ne (f _ _ e i b)
  have m := r _ _ e
  rcases ordinary_upper (writer_amount m) with c|c
  · exact Or.inl ⟨z,c⟩
  exact Or.inr ⟨i,c,Or.inr ⟨t,sync_only m c⟩⟩

/-- Both transfer kinds copy age and
do not switch from a germ donor to a
non-germ child. The only remaining
exception is the reversed cut above. -/
theorem germ_step (g : Grid A) (v : cleanStep A)
    (r : ageTable A) (f : germFinish A) (h : routeStep A p q)
    (i : (atCell A p).kind = .germ) (k : (atCell A p).age.val < s.U-1) :
    ((atCell A q).kind = .germ ∧ (atCell A q).age.val ≤ (atCell A p).age.val+1) ∨
      underflow A p q := by
  rcases h with h|h
  · rcases h.1 with (t|t)|t
    · exact germ_vertical A g v r f h t i k
    · obtain ⟨_,_,j,x,_,ng,_,e⟩ := t
      have l := (location A.M.L A.F (explained _ _ _ _ e.1).2.2.2.2.2.1).2.2
      have m := e.1.2.2.2.1.2.2.1
      rw [l] at m
      simp only [atCell,x] at i
      exact False.elim (ng (m.mpr i))
    have d := germ_data A t
    exact Or.inl ⟨d.2.2.2.1,by rw [d.2.2.2.2.1]; omega⟩
  exact germ_side A h i k

end
end Gacs.Paper.Fifteen
