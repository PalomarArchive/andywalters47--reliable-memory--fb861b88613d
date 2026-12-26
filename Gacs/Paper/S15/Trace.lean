module

public import Gacs.Paper.S15.Back

/-! Iterate the original backwards choice
of D15.6 on the first grid. There is one
actual vertex per row up to the first required
stop or the first unproved continuation. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {a b m n : ℕ} {ps : List Event}

def gridLink (p q : Event) :=
  steep A p q ∧ q.t = p.t+1 ∧ (atCell A p).kind.live ∧
    (atCell A q).kind.live ∧ A.h p.x p.t ∉ A.M.L.bad ∧ A.h q.x q.t ∉ A.M.L.bad

def segment (i : ℤ) (u : ℕ) (l : List Event) (j : ℤ) (v : ℕ) :=
  Chain (gridLink A) (tick i u) l (tick j v) ∧
    l.length+u = v ∧ |i-j| ≤ l.length ∧ intact A i u ∧ liveAt A i u

def stops (d : ℕ) (i : ℤ) (u : ℕ) := d = u ∨ seed A (tick i u)

/-- A grid segment consists of steep links
as printed and hence is an ordinary path. -/
theorem segment_path (p : segment A y m ps x n) :
    slow A (tick y m) ps (tick x n) ∧ path A (tick y m) ps (tick x n) := by
  have h : slow A (tick y m) ps (tick x n) := weaken p.1 fun _ _ e => e.1
  exact ⟨h,slow_path A h⟩

/-- The segment ending at the preceding
row can be extended by a single genuine
steep link. The length and displacement
are still the true ones. -/
theorem extend_grid {z : ℤ} (h : segment A y m ps z n)
    (f : intact A z n) (j : liveAt A z n)
    (u : intact A x (n+1)) (v : liveAt A x (n+1))
    (d : |z-x| ≤ 1) (e : steep A (tick z n) (tick x (n+1))) :
    segment A y m (ps ++ [tick x (n+1)]) x (n+1) := by
  obtain ⟨p,l,r,k⟩ := h
  have a : gridLink A (tick z n) (tick x (n+1)) :=
    ⟨e,by simp [tick],j,v,f,u⟩
  refine ⟨join p (.step a (.nil _)),?_,?_,k⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · rw [abs_le] at d r ⊢
    simp only [List.length_append,List.length_singleton]
    omega

/-- A backwards trace to any desired bottom
date, the actual zero-age germ start, or the
first unresolved step. Every link is steep.
The unresolved step is explicitly a damage
mark in the preceding triple or a separate
latent-to-germ activation. -/
theorem first_trace (g : Grid A) (r : LetterRules A)
    (h : intact A x n) (l : liveAt A x n) (e : a ≤ n) :
    ∃ m ≥ a, ∃ y ps, segment A y m ps x n ∧
      (stops A a y m ∨ (a < m ∧ obstruction A y m)) := by
  induction n generalizing x with
  | zero =>
    exact ⟨0,e,x,[],⟨.nil _,rfl,by simp,h,l⟩,Or.inl (Or.inl (by omega))⟩
  | succ n ih =>
    have q : segment A x (n+1) [] x (n+1) := ⟨.nil _,by simp,by simp,h,l⟩
    rcases lt_or_eq_of_le e with b|d
    · rcases grid_back A g r h l with f|k|⟨z,t,c,v,p⟩
      · exact ⟨_,e,x,[],q,Or.inl (Or.inr f)⟩
      · exact ⟨_,e,x,[],q,Or.inr ⟨b,k⟩⟩
      obtain ⟨m,w,y,ps,D,u⟩ := ih c v (by omega)
      exact ⟨m,w,y,_,extend_grid A D c v h l t p,u⟩
    exact ⟨_,e,x,[],q,Or.inl (Or.inl d)⟩

end
end Gacs.Paper.Fifteen
