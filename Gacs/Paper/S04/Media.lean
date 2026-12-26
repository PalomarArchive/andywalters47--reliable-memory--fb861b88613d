module

public import Gacs.Paper.S04.Aggregation

/-! Gács, math/0003117v2, §4.3 pp. 29–31. General media on
the infinite line. A cell is a nonvacant site with a body
of positive integer size. No alignment is implicit. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
noncomputable section

variable {S : Type} {B : ℕ} {v : Vacancy S} {a : Config ℤ S}

def body (x : ℤ) (B : ℕ) := Set.Ico x (x+B)

def separated (v : Vacancy S) (B : ℕ) (a : Config ℤ S) :=
  ∀ x y, occupied v (a x) → occupied v (a y) → x < y → x+B ≤ y

def coversLine (v : Vacancy S) (B : ℕ) (a : Config ℤ S) :=
  ∀ y, ∃ x, occupied v (a x) ∧ y ∈ body x B

/-- The arithmetic spacing condition gives disjoint bodies of
any two distinct cells in a legal configuration. -/
theorem disjoint_body (h : separated v B a) {x y : ℤ} (ne : x ≠ y)
    (hx : occupied v (a x)) (hy : occupied v (a y)) :
    Disjoint (body x B) (body y B) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨xz,zx⟩ ⟨yz,zy⟩
  rcases lt_or_gt_of_ne ne with l | r
  · exact (zx.trans_le (h x y hx hy l)).not_ge yz
  · exact (zy.trans_le (h y x hy hx r)).not_ge xz

/-- Conversely, disjoint positive-size bodies imply the
spacing condition. -/
theorem separated_of_disjoint
    (h : ∀ x y, x ≠ y → occupied v (a x) → occupied v (a y) →
      Disjoint (body x B) (body y B)) : separated v B a := by
  intro x y hx hy lt
  by_contra! early
  have in_left : y ∈ body x B := ⟨lt.le,early⟩
  exact Set.disjoint_left.mp (h x y lt.ne hx hy) in_left ⟨le_rfl,by omega⟩

def rightConstant (h : History ℤ S) :=
  ∀ x t, ∃ u > t, ∀ z, t ≤ z → z < u → h x z = h x t

def finiteSwitches (h : History ℤ S) :=
  ∀ x t, {u | u ≤ t ∧ switch h x u}.Finite

structure Regular (v : Vacancy S) (B : ℕ) (h : History ℤ S) : Prop where
  legal : ∀ t, separated v B (atTime h t)
  right : rightConstant h
  finite : finiteSwitches h

/-- Integer histories held between successive dates are
right-continuous in the discrete state space. -/
theorem right_discrete {h : History ℤ S} (d : discrete h) : rightConstant h := by
  intro x t
  refine ⟨_,Nat.lt_floor_add_one t,fun z l r => ?_⟩
  have f : ⌊z⌋₊ = ⌊t⌋₊ := (Nat.floor_eq_iff (zero_le : 0 ≤ z)).mpr
    ⟨(Nat.floor_le (zero_le : 0 ≤ t)).trans l,r⟩
  rw [d x z,d x t,f]

/-- Every finite interval has only finitely many switches of
any one site of a held discrete history. -/
theorem finite_discrete {h : History ℤ S} (d : discrete h) : finiteSwitches h := by
  intro x t
  apply ((Set.finite_Iic ⌊t⌋₊).image (fun n : ℕ => (n : Time))).subset
  rintro u ⟨le,change⟩
  obtain ⟨n,rfl⟩ := switches_integer d change
  exact ⟨n,(Nat.le_floor le),rfl⟩

/-- Ordinary discrete histories on the integer line give
regular histories with unit body size, for every vacancy choice. -/
theorem ordinary (v : Vacancy S) (r : Rows ℤ S) : Regular v 1 (hold r) :=
  ⟨fun _ _ _ _ _ lt => by omega,right_discrete (held_discrete _),
    finite_discrete (held_discrete _)⟩

structure Medium (S : Type) [MeasurableSpace S] where
  vacancy : Vacancy S
  size : ℕ
  positive : 0 < size
  configs : Set (Config ℤ S)
  histories : Set (History ℤ S)
  config_ok : ∀ a ∈ configs, separated vacancy size a
  history_ok : ∀ h ∈ histories, Regular vacancy size h ∧ ∀ t, atTime h t ∈ configs
  trajectories : ∀ {Ω : Type} [MeasurableSpace Ω] (η : RandomHistory Ω ℤ S),
    Filtration η.path → Prop
  paths_ok : ∀ {Ω : Type} [MeasurableSpace Ω] (η : RandomHistory Ω ℤ S)
    (A : Filtration η.path), trajectories η A → ∀ᵐ ω ∂η.law, η.path ω ∈ histories

def dwell (v : Vacancy S) (h : History ℤ S) (x : ℤ) (s : S) (a b : Time) :=
  occupied v s ∧ a < b ∧ switch h x a ∧ switch h x b ∧ h x a = s

def spaceTimeBody (B : ℕ) (x : ℤ) (a b : Time) :=
  body x B ×ˢ Set.Ico a b

def lattice (v : Vacancy S) (B : ℕ) (a : Config ℤ S) :=
  ∀ x, occupied v (a x) → ∃ i : ℤ, x = i*B

def latticeHistory (v : Vacancy S) (B : ℕ) (T : Time) (h : History ℤ S) :=
  Regular v B h ∧ (∀ t, lattice v B (atTime h t)) ∧
    ∀ x s a b, dwell v h x s a b → ∃ j k : ℕ, j < k ∧ a = j*T ∧ b = k*T

def ruleAt (Tr : Transition S) (h : History ℤ S) (x : ℤ) (t : Time) (B : ℕ) :=
  Tr (h (x-B) t,h x t,h (x+B) t)

def sized (v : Vacancy S) (B : ℕ) (T : Time) (Tr : Transition S) (h : History ℤ S) :=
  0 < B ∧ 0 < T ∧ latticeHistory v B T h ∧
    ∀ x t, T ≤ t → h x t = ruleAt Tr h x (t-T) B

end
end Gacs.Paper
