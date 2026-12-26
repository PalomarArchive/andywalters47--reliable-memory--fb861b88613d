module

public import Gacs.Paper.S20.Cluster

/-! Consumer F, Algorithm 19.7 and
20.2 part 2. Three separated evaluations,
then a bitwise majority. Outside the two
possible symbol pairs, the vote must be
installed without a copy fault. No product
or independence of these errors is used. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer}

def three (f : Fin 3 → Set Time) (D : Set Time) :=
  ∃ j : Fin 3, ∀ k, k ≠ j → Disjoint (f k) D

def separated (s : Level) (f : Fin 3 → Set Time) :=
  ∀ i j, i ≠ j → ∀ t ∈ f i, ∀ u ∈ f j, ¬narrow s t u

/-- An actual upper guard leaves at
least two executions of a separated
triple free of lower computation faults. -/
theorem good_two (r : Reader s L A) (h : History ℤ L.S) {x : ℤ} {a : Time}
    (g : guarded r h x a false) {f : Fin 3 → Set Time} (z : separated s f) :
    three f {t | smudge s L h x a t} := by
  by_cases e : ∃ j t, t ∈ f j ∧ smudge s L h x a t
  · obtain ⟨j,t,p,q⟩ := e
    refine ⟨j,fun k d => Set.disjoint_left.mpr ?_⟩
    exact fun u b c => z j k d.symm t p u b (brief r h g q c)
  exact ⟨0,fun k _ => Set.disjoint_left.mpr fun u b c => e ⟨k,u,b,c⟩⟩

/-- A single dissenting evaluation at
any index cannot change the installed
bit when the others agree. -/
theorem majority_correct (v : Fin 3 → Bool) (j : Fin 3) (z : Bool)
    (h : ∀ i, i ≠ j → v i = z) : majority v = z := by
  fin_cases j
  · rw [majority,h 1 (by decide),h 2 (by decide)]
    cases z <;> simp
  · rw [majority,h 0 (by decide),h 2 (by decide)]
    cases z <;> simp
  · rw [majority,h 0 (by decide),h 1 (by decide)]
    cases z <;> simp

abbrev symbols {S : Type} (p : Packet s S) :=
  Block p.Symbol (p.length+2*p.t)

def outside (starts : Fin 2 → ℕ) (i : ℕ) :=
  ∀ j, ¬(starts j ≤ i ∧ i < starts j+2)

structure Voted {S : Type} (p : Packet s S) (D : Set Time)
    (z : p.Data) (v : Block S s.Q) where
  rounds : Fin 3 → Set Time
  margin : separated s rounds
  positions : Fin 2 → ℕ
  vote : Fin 3 → symbols p
  right : ∀ k, Disjoint (rounds k) D → ∀ i : Fin (p.length+2*p.t), outside positions i.val →
    vote k i = p.code.encode z i
  installed : ∀ i : Fin (p.length+2*p.t), outside positions i.val → ∀ j,
    p.read v i j = majority (fun k => vote k i j)

/-- A triple vote with room for both
actual damaged symbol pairs yields exactly
the error condition consumed by the code,
including positions copied over distance. -/
theorem voted_close (r : Reader s L A) (h : History ℤ L.S) {x : ℤ} {a : Time}
    (g : guarded r h x a false) {p : Packet s L.S} {z : p.Data} {v : Block L.S s.Q}
    (k : Voted p {t | smudge s L h x a t} z v) : Nineteen.close p v z := by
  obtain ⟨j,d⟩ := good_two r h g k.margin
  refine ⟨k.positions,?_⟩
  intro i m
  by_contra u
  have safe : outside k.positions i.val := fun j' y => u ⟨j',y⟩
  apply m
  funext l
  rw [k.installed i safe]
  exact majority_correct _ j _ (fun u' q => congrFun (k.right u' (d u' q) i safe) l)

end
end Gacs.Paper.Twenty
