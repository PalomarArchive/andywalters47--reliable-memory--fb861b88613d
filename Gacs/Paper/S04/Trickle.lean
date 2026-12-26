module

public import Gacs.Paper.S04.Simulation

/-! Gács, math/0003117v2, Definitions 4.25–4.26 and
Example 4.27, pp. 39–40. The estimate is unconditional
on the difference of events. All dates are nonnegative. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Word Path)
noncomputable section

variable {Ω A S V W : Type} [MeasurableSpace Ω]
  [MeasurableSpace A] [MeasurableSpace S] {Q : ℕ}

def nearDate (D t u : Time) := t < u+D ∧ u ≤ t+D

def stationary (v : Vacancy A) (F : A → V) (D : Time)
    (h : History ℤ A) (x : ℤ) (t : Time) :=
  ∀ u, nearDate D t u → occupied v (h x u) ∧ F (h x u) = F (h x t)

def reflects (φ : BlockCode A S Q) (F : A → V) (spec : V → V → Prop)
    (D : Time) (h : History ℤ A) (g : History ℤ S) (x y : ℤ) (i : Fin Q) (t : Time) :=
  ∀ u, nearDate D t u → spec (F (φ.encode (g y u) i)) (F (h x u))

def missed (v : Vacancy A) (v' : Vacancy S) (φ : BlockCode A S Q)
    (F : A → V) (G : S → W) (spec : V → V → Prop) (D D' : Time)
    (η : Ω → History ℤ A) (ζ : Ω → History ℤ S)
    (x y : ℤ) (i : Fin Q) (t : Time) :=
  {ω | stationary v' G D' (ζ ω) y t} \
    {ω | stationary v F D (η ω) x t ∧ reflects φ F spec D (η ω) (ζ ω) x y i t}

def trickles (M : Medium A) (N : Medium S) (Φ : Maps A S)
    (φ : BlockCode A S Q) (F : A → V) (G : S → W) (spec : V → V → Prop)
    (D D' : Time) (ε : ℝ) :=
  0 < D ∧ 0 < D' ∧ N.size = Q*M.size ∧
  (∀ a ∈ N.configs, emits φ N.vacancy M.size a (Φ.encode a)) ∧
  ∀ {U : Type} [MeasurableSpace U] (η : RandomHistory U ℤ A)
    (f : Filtration η.path) (a : Config ℤ S), a ∈ N.configs →
      M.trajectories η f → starts η (Φ.encode a) →
      ∀ (y : ℤ) (i : Fin Q) (t : Time),
        η.law.real (missed M.vacancy N.vacancy φ F G spec D D' η.path
          (Φ.project ∘ η.path) (seat y M.size i) y i t) < ε

def changes (η : Ω → History ℤ A) (x : ℤ) (T : Time) :=
  {ω | ∃ t < T, η ω x t ≠ η ω x 0}

def initiallyStable (M : Medium A) (a : Config ℤ A) (ε : ℝ) (T : Time) :=
  ∀ {U : Type} [MeasurableSpace U] (η : RandomHistory U ℤ A)
    (f : Filtration η.path), M.trajectories η f → starts η a →
    ∀ x, η.law.real (changes η.path x T) < ε

/-- The central observation time always lies in the stability
window when the radius is positive. The open left edge can
extend back before the initial instant. -/
theorem at_center {D : Time} (pos : 0 < D) (t : Time) : nearDate D t t :=
  ⟨lt_add_of_pos_right _ pos,le_self_add⟩

omit [MeasurableSpace A] in
/-- At unit periods no held discrete history can change before
the first positive integer time. -/
theorem before_one {h : History ℤ A} (held : discrete h) (x : ℤ) {t : Time} (e : t < 1) :
    h x t = h x 0 := by
  have z : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr e
  rw [held x t,z,Nat.cast_zero]

/-- Example 4.27 at the unit scale. Any discrete perturbation
satisfies the initial stability test at every positive error
threshold, irrespective of the initial configuration. -/
theorem stable_perturb {Tr : Transition A} {p δ : ℝ} (hδ : 0 < δ)
    {η : RandomHistory Ω ℤ A} {f : Filtration η.path}
    (r : Perturb Tr p η f) (x : ℤ) :
    η.law.real (changes η.path x 1) < δ := by
  have none : changes η.path x 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨t,lt,ne⟩
    exact ne (before_one (r.held ω) x lt)
  rwa [none,measureReal_empty]

end
end Gacs.Paper
