module

public import Gacs.Paper.S14.Purge

/-! Reading Algorithms 14.4–14.5 alongside D10.7,
10.10 and 10.12, before resolving their interaction.
This file treats one direction at a time. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Alphabet Rules)

def createFlag (near old : Bool) (w : Counter p₀) : Bool × Counter p₀ :=
  if near then (false,loaded p₀) else
    (old || (waitStep true w).1,(waitStep true w).2)

/-- For an adjacent neighbor the Create flag is
cleared in one invocation. For a missing neighbor a
raised flag stays raised, with no test of Dying. -/
theorem immediate (w : Counter p₀) (old : Bool) :
    (createFlag true old w).1 = false ∧ (createFlag false true w).1 = true := by
  simp [createFlag]

def launch (old : Bool) (w : Counter p₀) : ℕ → Bool × Counter p₀
  | 0 => (old,w)
  | n+1 => createFlag false (launch old w n).1 (launch old w n).2

/-- In the uninterrupted absence of a neighbor the
first request from the printed default is made after
p₀ calls. -/
theorem request_after (n : ℕ) :
    (launch false (loaded p₀) n).2 = continuous p₀ n ∧
    ((launch false (loaded p₀) n).1 = true ↔ p₀ ≤ n) := by
  induction n with
  | zero => simp [launch,continuous,p₀]
  | succ n ih =>
    rw [launch,createFlag]
    simp only [Bool.false_eq_true,ite_false,ih.1,Bool.or_eq_true,ih.2]
    refine ⟨rfl,?_⟩
    by_cases h : n < p₀
    · rw [first_action h]; omega
    · omega

variable {S A : Type} {L : Alphabet S A} {Tr : Input S → A}

/-- An adjacent latent site and the missing site
must give the same deterministic output in C10.10.
With an initially raised flag, the unmodified adjacency
test of Create gives opposite outputs on these inputs. -/
theorem raw_impossible (law : Rules L Tr) {u v : Input S} (j : Bool)
    (a : Ten.clean L u) (b : Ten.clean L v) (x : u.center = v.center)
    (r : u.side (!j) = v.side (!j)) (k : u.adjacent (!j) = v.adjacent (!j))
    (l : u.side j ∈ L.latent) (m : ¬ L.present (v.side j))
    (near : u.adjacent j = true) (far : v.adjacent j = false)
    (w : Counter p₀) (flag : A → Bool)
    (first : flag (Tr u) = (createFlag (u.adjacent j) true w).1)
    (second : flag (Tr v) = (createFlag (v.adjacent j) true w).1) : False := by
  have e := law.latentNeighbor u v j a b x r k l m
  rw [e,second,near,far] at first
  simp [createFlag] at first

def empty (L : Alphabet S A) : Input S :=
  ⟨L.vacancy.vac,fun _ => L.vacancy.vac,fun _ => false⟩

/-- A nonvacant Birth output at a wholly vacant
triple makes Vac itself a potential creator under the
literal state test of 10.12. -/
theorem empty_potential {y : S} (h : Ten.produced L Tr (empty L) y)
    (p : L.present y) (j : Bool) :
    Ten.potential L Tr j L.vacancy.vac y :=
  ⟨p,empty L,rfl,rfl,rfl,h⟩

/-- In particular, literal 10.16(f) fails in a
sufficiently wide, wholly vacant time strip even
without any neighboring cell to issue a request.
This is the failure predicate before the cleanliness
gate of the computation test. -/
theorem empty_strip {y : S} (h : Ten.produced L Tr (empty L) y)
    (p : L.present y) {B : ℕ} (P : Ten.Period) (η : History ℤ S) (x : ℤ) (a : Time)
    (vac : ∀ t, a ≤ t → t ≤ a+3*P.upper →
      ∀ z, |z-x| ≤ B → η z t = L.vacancy.vac) :
    Ten.printedNoBirth L Tr B P η x a := by
  have missing : ¬ L.present L.vacancy.vac := fun e => e L.vacancy.empty
  refine ⟨?_,?_,?_⟩
  · intro t l r
    rw [vac t l r x (by simp)]
    exact missing
  · intro t l r
    have d : a+2*P.upper ≤ a+3*P.upper :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    refine ⟨true,y,?_⟩
    rw [vac t l (r.trans d) _ (by simp [Ten.shift])]
    exact empty_potential h p _
  · intro t l r z _ k
    rw [vac t l r z k.le]
    exact missing

end
end Gacs.Paper.Fourteen
