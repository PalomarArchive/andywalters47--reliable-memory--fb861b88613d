module

public import Gacs.Paper.Time19.PressureCensusLineGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

def uniformOn (e : Round g) (c : ℤ) (P : Time → Prop) :=
  ∀ t, P t → ∀ i, censusAt e c i t → ∀ u, P u → ∀ k, censusAt e c k u →
    datedAge e c i t = datedAge e c k u → reading e c i t = reading e c k u

def matchesOn (e : Round g) (c : ℤ) (P : Time → Prop) (f : ℕ → ℕ) :=
  ∀ t, P t → ∀ i, censusAt e c i t → f (datedAge e c i t) = reading e c i t

theorem uniformOn.law {P : Time → Prop} (h : uniformOn e c P) :
    ∃ f, matchesOn e c P f := by
  let seen (a m : ℕ) := ∃ t, P t ∧ ∃ i, censusAt e c i t ∧ datedAge e c i t = a ∧ reading e c i t = m
  let f (a : ℕ) := if v : ∃ m, seen a m then v.choose else 1
  refine ⟨f,fun t pt i read => ?_⟩
  have has : ∃ m, seen (datedAge e c i t) m := ⟨_,t,pt,i,read,rfl,rfl⟩
  dsimp only [f]
  rw [dite_eq_left has]
  obtain ⟨q,pq,j,z,age,record⟩ := has.choose_spec
  exact record.symm.trans (h q pq j z t pt i read age)

theorem common.agree (h : common e c b) (dt : t ≤ b) (first : censusAt e c i t)
    (du : u ≤ b) (last : censusAt e c k u) (eq : datedAge e c i t = datedAge e c k u) :
    reading e c i t = reading e c k u := by
  obtain ⟨f,pay⟩ := h
  rw [reading,reading,←pay _ dt _ first,←pay _ du _ last,eq]

def priorRows (b u : Time) := u ≤ b ∧ ⌊u⌋₊ < ⌊b⌋₊

theorem priorLaw (h : ∀ t ≤ b, ⌊t⌋₊ < ⌊b⌋₊ → common e c t) :
    ∃ f, matchesOn e c (priorRows b) f := by
  apply uniformOn.law
  intro t ht i first u hu k last eq
  rcases le_total t u with before|after
  · exact (h u hu.1 hu.2).agree before first le_rfl last eq
  exact (h t ht.1 ht.2).agree le_rfl first after last eq

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
