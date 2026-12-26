module

public import Gacs.Paper.S17.ApertureBack

/-! §17.2. A failed paid rear link requires an earlier surviving interior member. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Rims j.s} {n : ℕ}

/-- If the whole strip from a particular rear link to the
waiting edge was empty, the earliest granted member entered
across that rear link. The forward option contradicts the
actual absence of the target. -/
theorem rear_receipt (f : funded j.s)
    (safe : j.watchedRow x a b) (stay : Retained j.A x a b)
    (age : ∀ z, r.L ≤ z → z < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x z) a b)
    (turn : k < r.length) (gone : missingAt j.A x r a k)
    (start : rounds j.A a k ≤ t) (halt : t ≤ rounds j.A a (k+1)) (stop : t ≤ b)
    (low : n < k)
    (empty : ∀ z ≤ n, ¬member j.A (Seventeen.baseAt j.A x (r.behind k z)) a)
    (live : ∀ z ≤ n, member j.A (Seventeen.baseAt j.A x (r.behind k z)) t) :
    entryEdge j.A x a t (rearIndex r k n) := by
  have move := r.motion turn
  have short := turn
  unfold Rims.length at short
  have nt : a ≤ t := le_self_add.trans start
  have absent := gone t start halt
  change ¬member j.A (Seventeen.baseAt j.A x (r.addr (k+1))) t at absent
  have one := r.inside
  cases dir : r.rightward
  · have h : r.L < r.addr k ∧ r.addr k+n < r.R ∧ r.addr (k+1) = r.addr k-1 := by
      simp [Rims.addr,dir]
      omega
    have slice := contact_boundary (j:=j) (l:=r.addr k) (m:=r.addr k+n+1) f safe stay
      age nt stop h.1.le (by omega) (by omega)
    have through (z) (l : r.addr k ≤ z) (_u : z < r.addr k+n+1) :
        r.behind k (z-r.addr k) = z := by
      simp only [Rims.behind,dir,Bool.false_eq_true,ite_false]
      omega
    rcases slice (fun z l u => by rw [←through z l u]; exact empty _ (by omega))
        (fun z l u => by rw [←through z l u]; exact live _ (by omega)) with ⟨_,old⟩|⟨_,kept⟩
    · have g : j.priorPair x a t b (r.addr k-1) := Or.inl old
      rw [h.2.2] at absent
      exact (absent (g.paid f safe stay (by omega) stop).1).elim
    simpa [rearIndex,Rims.behind,dir] using kept
  have h : r.L+n ≤ r.addr k ∧ r.addr k+1 < r.R ∧ r.addr (k+1) = r.addr k+1 := by
    simp [Rims.addr,dir]
    omega
  have slice := contact_boundary (j:=j) (l:=r.addr k-n) (m:=r.addr k+1) f safe stay
    age nt stop (by omega) h.2.1.le (by omega)
  have through (z) (_l : r.addr k-n ≤ z) (u : z < r.addr k+1) :
      r.behind k (r.addr k-z) = z := by
    simp only [Rims.behind,dir,ite_true]
    omega
  rcases slice (fun z l u => by rw [←through z l u]; exact empty _ (by omega))
      (fun z l u => by rw [←through z l u]; exact live _ (by omega)) with ⟨_,kept⟩|⟨_,old⟩
  · simpa [rearIndex,Rims.behind,dir,Nat.sub_sub] using kept
  have g : j.priorPair x a t b (r.addr k) := Or.inl old
  rw [h.2.2] at absent
  exact (absent (g.paid f safe stay (by omega) stop).2.1).elim
end Stage

end
end Gacs.Paper.Frontier
