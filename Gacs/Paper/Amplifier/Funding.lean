module

public import Gacs.Paper.Amplifier.Harvest

/-! Consumer E for C, §20.3. Use only
actual trajectories from the homogeneous
row. All probabilities and all adaptive
prices refer to that single PCA. No
independent simulated law is assumed. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Seven (region covers)
variable {b : Bottom} {c : ℝ} (u : Orbit b) (m : Trial b c)

def Sources := ∀ n x a, ∃ work : Work b.plan n x a, Nonempty (Harvest u m n x a work)

structure Funded : Prop where
  history : ∀ w, w ∈ starts m → ∀ n, reliable u m n w
  fresh : ∀ n, randomPaid u m n
  events : ∀ n i x a, covers m.matrix (region ((rob u m n).support (.comp i x a)))
    (compEvent u m n i x a) (Ten.bound (bias b.plan.R m.η n) i)

/-- The physical coin, one stopped copy
and the work-area bill per successor pay
all random tests at every height. -/
theorem all_random (h : StepClean u m) (z : Sources u m) (n : ℕ) :
    randomPaid u m n := by
  induction n with
  | zero => exact first_random u m
  | succ n ih =>
    intro j x a
    obtain ⟨w,⟨k⟩⟩ := z n x a
    exact harvest_paid u m n x a ih h w k j

/-- From the adjacent deterministic
and randomization bridges follows the
robust part of the amplifier needed in
the homogeneous proof. Restoration is
available unconditionally in actual_damage. -/
theorem funded (h : StepClean u m) (z : Sources u m) : Funded u m := by
  have k := all_random u m h z
  refine ⟨fun w e => deterministic u m h e,k,?_⟩
  intro n i x a
  by_cases g : ∃ j, i = .rand j
  · obtain ⟨j,rfl⟩ := g
    exact Seven.monotone (k n j x a) (included u m n j x a) Set.Subset.rfl le_rfl
  have f : compEvent u m n i x a = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w z'
    obtain ⟨init,d,bad⟩ := in_original u m n i x a z'
    exact (deterministic u m h init n).2 x a i (not_exists.mp g) d bad
  rw [f]
  exact Seven.impossible _ _ _

def ColorStep (n : ℕ) (w : Sample b) :=
  ∀ s, lasts (shown u) w s n ∧ descends (shown u) w s n

def Preserves := ∀ n w, w ∈ starts m → reliable u m n w → reliable u m (n+1) w →
  ColorStep u n w

/-- Adjacent proofs of lasting and
descending color apply simultaneously,
with probability one, under the actual
law. Only correctness of the initial
row needs an exceptional null set. -/
theorem coloring (p : Funded u m) (h : Preserves u m) :
    ∀ᵐ w ∂m.μ, ColorLaws (shown u) w := by
  filter_upwards [m.runs.2.1] with w init
  exact fun n => h n w init (p.history w init n) (p.history w init (n+1))

def Amplifies (u : Orbit b) (c : ℝ) :=
  ∀ m : Trial b c, StepClean u m ∧ Sources u m ∧ Preserves u m ∧
    (Funded u m → SelfOrganization m (shown u))

/-- The precise Theorem 3.1 follows
from one orbit of finite media per
exponent with the adjacent properties
and the self-organization implication.
All inputs are still required. -/
theorem target_of_amplifier (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Ready g.plan ∧ ∃ v : Orbit g, Amplifies v d) : SelfOrg.WideTarget := by
  apply target_of_color
  intro d k
  obtain ⟨g,l,v,s⟩ := h d k
  refine ⟨g,l,shown v,?_⟩
  intro r
  obtain ⟨a,o,w,f⟩ := s r
  have p := funded v r a o
  exact ⟨f p,coloring v r p w⟩

end
end Gacs.Paper.SelfOrg
