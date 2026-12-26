module

public import Gacs.Paper.S17.Before

/-! Lemma 17.2(4–5) → §20.2. Use the earliest installed
member of any interval originally empty of members. This
does not impose a total ordering on simultaneous switches. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {l r : ℕ}

def row (A : Scene s S D) (x : ℤ) (u : Time) (i : ℕ) :=
  atCell A ⟨baseAt A x i,u⟩

def joint (A : Scene s S D) (x : ℤ) (u : Time) (i : ℕ) :=
  siblings (row A x u i) (row A x u (i+1)) true

/-- Within a finite interval with no initial member and with
all members present at the deadline, one physical arrival has
no strictly earlier member in the interval. -/
theorem earliest (q : Ground A) (k : a ≤ t) (c : l < r)
    (h : ∀ i, l ≤ i → i < r → ¬member A (baseAt A x i) a)
    (g : ∀ i, l ≤ i → i < r → member A (baseAt A x i) t) :
    ∃ i b, l ≤ i ∧ i < r ∧ b ≤ t ∧ Entrance A (baseAt A x i) a b ∧
      ∀ j, l ≤ j → j < r → ∀ u, a ≤ u → u < b → ¬member A (baseAt A x j) u := by
  let I := Finset.Ico l r
  have first : ∀ i, ∃ b, i ∈ I → b ≤ t ∧ Entrance A (baseAt A x i) a b := by
    intro i
    by_cases w : i ∈ I
    · obtain ⟨e,v⟩ := Finset.mem_Ico.mp w
      obtain ⟨b,m,n,sw,f,o⟩ := firstExit (x := baseAt A x i)
        (P := fun y => (A.F y).kind ≠ .member) q.regular.right q.regular.finite k
        (h i e v) (not_not.mpr (g i e v))
      exact ⟨b,fun _ => ⟨n,m,sw,not_not.mp f,o⟩⟩
    exact ⟨a,fun z => (w z).elim⟩
  choose d p using first
  obtain ⟨i,m,min₀⟩ := Finset.exists_min_image I d ⟨l,Finset.mem_Ico.mpr ⟨le_rfl,c⟩⟩
  obtain ⟨e,v⟩ := Finset.mem_Ico.mp m
  obtain ⟨k₀,f⟩ := p i m
  refine ⟨i,d i,e,v,k₀,f,?_⟩
  intro j l₀ r₀ u b y
  have z : j ∈ I := Finset.mem_Ico.mpr ⟨l₀,r₀⟩
  exact (p j z).2.old u b (y.trans_le (min₀ j z))

end
end Gacs.Paper.Seventeen
