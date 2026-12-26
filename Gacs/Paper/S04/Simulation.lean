module

public import Gacs.Paper.S04.BlockSimulation

/-! Gács, math/0003117v2, §4.6, pp. 37–38. Separate the
two maps of (4.6) from the proof that a particular pair gives
a simulation. The probability space and the filtration must
remain the same when decoding. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
noncomputable section

variable {A S Ω : Type} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {M : Medium A} {N : Medium S}

structure Maps (A S : Type) where
  encode : Config ℤ S → Config ℤ A
  decode : Config ℤ A → Config ℤ S
  project : History ℤ A → History ℤ S

def starts (η : RandomHistory Ω ℤ A) (a : Config ℤ A) :=
  ∀ᵐ ω ∂η.law, atTime (η.path ω) 0 = a

structure Relation (Φ : Maps A S) (η : RandomHistory Ω ℤ A) (f : Filtration η.path)
    (ζ : RandomHistory Ω ℤ S) (g : Filtration ζ.path) : Prop where
  same_law : ζ.law = η.law
  same_time : g.know = f.know
  history : ∀ ω, ζ.path ω = Φ.project (η.path ω)

structure Simulates (M : Medium A) (N : Medium S) (Φ : Maps A S) : Prop where
  input : ∀ a ∈ N.configs, Φ.encode a ∈ M.configs
  output : ∀ w ∈ M.configs, Φ.decode w ∈ N.configs
  code : ∀ a ∈ N.configs, Φ.decode (Φ.encode a) = a
  history : ∀ h ∈ M.histories, Φ.project h ∈ N.histories
  lift : ∀ {W : Type} [MeasurableSpace W] (η : RandomHistory W ℤ A)
    (f : Filtration η.path) (a : Config ℤ S), a ∈ N.configs →
      M.trajectories η f → starts η (Φ.encode a) →
      ∃ (ζ : RandomHistory W ℤ S) (g : Filtration ζ.path),
        Relation Φ η f ζ g ∧ N.trajectories ζ g ∧ starts ζ a

/-- Every pair that really simulates in the sense of Definition
4.23 supplies a code on the two sets of legal configurations. -/
def configurationCode {Φ : Maps A S} (s : Simulates M N Φ) : Code N.configs M.configs where
  encode a := ⟨Φ.encode a,s.input a a.property⟩
  decode w := ⟨Φ.decode w,s.output w w.property⟩
  inverse a := Subtype.ext (s.code a a.property)

def nonanticipating (M : Medium A) (Φ : Maps A S) :=
  ∀ {W : Type} [MeasurableSpace W] (η : RandomHistory W ℤ A)
    (f : Filtration η.path), M.trajectories η f → ∀ t : Time,
    Measurable[f.know t] (fun ω => atTime (Φ.project (η.path ω)) t)

def covariant (Φ : Maps A S) :=
  (∀ a, Φ.encode (shift a) = shift (Φ.encode a)) ∧
  (∀ w, Φ.decode (shift w) = shift (Φ.decode w)) ∧
  ∀ h, Φ.project (shiftHistory h) = shiftHistory (Φ.project h)

def lookback (u t τ : Time) := τ ≤ t ∧ (u = 0 → τ = t) ∧ (0 < u → t < τ+u)

def depends (Φ : Maps A S) (l r : ℤ) (u : Time) :=
  ∀ (h g : History ℤ A) (x : ℤ) (t : Time),
    (∀ y τ, x+l ≤ y → y ≤ x+r → lookback u t τ → h y τ = g y τ) →
      Φ.project h x t = Φ.project g x t

structure Local (M : Medium A) (Φ : Maps A S) : Prop where
  adapted : nonanticipating M Φ
  shift_invariant : covariant Φ
  rectangle : ∃ l r u, l ≤ r ∧ depends Φ l r u

/-- At zero lookback the dependence set is the present
configuration, the memoryless case on page 38. -/
theorem zero_lookback (t τ : Time) : lookback 0 t τ ↔ τ = t := by
  exact ⟨fun h => h.2.1 rfl,fun eq => ⟨eq.le,fun _ => eq,fun h => (lt_irrefl _ h).elim⟩⟩

/-- At a positive duration the point is strictly after the
left endpoint and includes the right endpoint. Dates below
zero never enter. -/
theorem positive_lookback {u : Time} (pos : 0 < u) (t τ : Time) :
    lookback u t τ ↔ τ ≤ t ∧ t < τ+u :=
  ⟨fun h => ⟨h.1,h.2.2 pos⟩,fun h => ⟨h.1,fun e => (pos.ne' e).elim,fun _ => h.2⟩⟩

/-- A simulation transfers existence of a trajectory on an
encoded input to existence on that same underlying probability
space at the upper level. -/
theorem lift_exists {Φ : Maps A S} (s : Simulates M N Φ)
    {a : Config ℤ S} (valid : a ∈ N.configs)
    (η : RandomHistory Ω ℤ A) (f : Filtration η.path)
    (path : M.trajectories η f) (init : starts η (Φ.encode a)) :
    ∃ (ζ : RandomHistory Ω ℤ S) (g : Filtration ζ.path),
      ζ.law = η.law ∧ g.know = f.know ∧ N.trajectories ζ g ∧ starts ζ a := by
  obtain ⟨ζ,g,rel,ok,e⟩ := s.lift η f _ valid path init
  exact ⟨ζ,g,rel.same_law,rel.same_time,ok,e⟩

end
end Gacs.Paper
