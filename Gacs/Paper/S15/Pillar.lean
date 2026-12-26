module

public import Gacs.Paper.S15.Column

/-! Vertical portions of the scan in part 2
of Skirting. Record the latest unbroken run
of live letters and construct its exact list
of vertices instead of assuming a path. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {a m n : ℕ}

def lived (y : ℤ) (b c : ℕ) := ∀ i, b ≤ i → i ≤ c → liveAt A y i

def starts (y : ℤ) (b c : ℕ) :=
  c = b ∨ ∃ t, c = t+1 ∧ b ≤ t ∧ ¬liveAt A y t

/-- A live point has a final unbroken
run down to the requested date or the
latest activation from a nonlive state. -/
theorem latest_live (k : a ≤ n) (v : liveAt A y n) :
    ∃ b, a ≤ b ∧ b ≤ n ∧ lived A y b n ∧ starts A y a b := by
  induction n with
  | zero =>
    exact ⟨0,k,le_rfl,fun i _ f => (show i = 0 by omega).symm ▸ v,Or.inl (by omega)⟩
  | succ n ih =>
    have end' : lived A y (n+1) (n+1) :=
      fun _ l h => (le_antisymm h l).symm ▸ v
    rcases lt_or_eq_of_le k with d|d
    · by_cases e : liveAt A y n
      · obtain ⟨b,l,r,t,f⟩ := ih (by omega) e
        refine ⟨b,l,by omega,fun i w m => ?_,f⟩
        rcases lt_or_eq_of_le m with g|g
        · exact t i w (by omega)
        exact g.symm ▸ v
      exact ⟨_,k,le_rfl,end',Or.inr ⟨_,rfl,by omega,e⟩⟩
    exact ⟨_,k,le_rfl,end',Or.inl d.symm⟩

def pillar (y : ℤ) (b c : ℕ) (ps : List Event) :=
  stretch A y b ps y c ∧ Chain (vertical A) (tick y b) ps (tick y c)

/-- The unbroken run in a clean column
has a purely vertical trace of the exact
number of row intervals, all steep. -/
theorem vertical_stretch (g : Grid A) (k : m ≤ n) (l : lived A y m n)
    (h : ∀ t, m ≤ t → t ≤ n → intact A y t) :
    ∃ ps, pillar A y m n ps := by
  induction n with
  | zero =>
    have f : m = 0 := by omega
    subst m
    exact ⟨[],⟨.nil _,rfl,by simp,h _ k k,l _ k k⟩,.nil _⟩
  | succ n ih =>
    rcases lt_or_eq_of_le k with f|f
    · have u : m ≤ n := by omega
      obtain ⟨ps,b,t⟩ := ih u (fun i j e => l i j (by omega)) (fun i j e => h i j (by omega))
      have v := h n u (by omega)
      have w := h _ k le_rfl
      have o := l n u (by omega)
      have j := grid_vertical A g v w o
      have r : rowStep A (tick y n) (tick y (n+1)) :=
        ⟨Or.inl (Or.inl j),by simp [tick],o,l _ k le_rfl,v,w⟩
      exact ⟨_,extend_stretch A b (by simp) r,join t (.step j.1 (.nil _))⟩
    subst m
    exact ⟨[],⟨.nil _,by simp,by simp,h _ k k,l _ k k⟩,.nil _⟩

/-- One I₁ band suffices for a vertical
run at its center or either physical neighbor. -/
theorem pillar_in (g : Grid A) (k : a ≤ n) (h : band A x a n)
    (b : |y-x| ≤ 1) (v : liveAt A y n) :
    ∃ t, a ≤ t ∧ t ≤ n ∧ starts A y a t ∧ ∃ ps, pillar A y t n ps := by
  obtain ⟨t,f,d,l,r⟩ := latest_live A k v
  exact ⟨t,f,d,r,vertical_stretch A g d l (fun _ i j =>
    in_band A g h (show |y-x| ≤ 2 by omega) (f.trans i) j)⟩

end
end Gacs.Paper.Fifteen
