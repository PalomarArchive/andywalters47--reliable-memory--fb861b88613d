module

public import Gacs.Paper.S21.Endgame
public import Gacs.Paper.S11.Medium
public import Gacs.Paper.S14.Tests

/-! Consumers E and L. Interpret every §10
medium and every adjacent decoding map
on one physical path. Bottom states are
the actual augmented PCA letters. Upper
letters need finite deterministic fields
and a color and colony readout. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

structure Layer where
  S : Type
  D : Type
  finite : Finite S
  L : Ten.Alphabet S D
  Tr : Ten.Input S → D
  valid : Ten.Rules L Tr
  display : S → Paint

def Layer.paint (r : Layer) (y : r.S) : Option Paint :=
  if r.L.present y then some (r.display y) else none

structure Floors (b : Bottom) where
  col : Strong.Word (b.q+1) → Bool
  asleep : ∀ j ∈ b.latent, col j = false
  upper : ℕ → Layer

variable {b : Bottom} {c : ℝ}

def floorAt (u : Floors b) : ℕ → Layer
  | 0 => ⟨Ten.Base b.q,Strong.Word b.q × Bool,inferInstance,firstAlphabet b.latent b.fit,
    Ten.baseTr b.tr,sleep_rules b.latent b.fit b.marked,
    fun z => ⟨Strong.read b.color z.1,u.col z.1⟩⟩
  | i+1 => u.upper i

structure Orbit (b : Bottom) where
  levels : Floors b
  decode : ∀ n, History ℤ (floorAt levels n).S → History ℤ (floorAt levels (n+1)).S

variable (u : Orbit b)

abbrev layer (n : ℕ) := floorAt u.levels n

def hist : ∀ n, Sample b → History ℤ (layer u n).S
  | 0 => Ten.mark b.tr
  | n+1 => u.decode n ∘ hist n

def shown : Image b where
  col := u.levels.col
  asleep := u.levels.asleep
  upper n w x t := (layer u (n+1)).paint (hist u (n+1) w x t)

/-- At every level the display used in
§21 is exactly the occupied letter's
two observed fields. Vacant letters have
no display, including bottom damage. -/
theorem see_hist (n : ℕ) (w : Sample b) (x : ℤ) (t : Time) :
    see (shown u) n w x t = (layer u n).paint (hist u n w x t) := by
  cases n with
  | zero =>
    have aux (p q : Prop) [Decidable p] [Decidable q] (d : Paint)
        (e : q ↔ ¬p) : (if p then none else some d) = (if q then some d else none) := by
      by_cases h : p <;> simp [e,h]
    rw [see,Layer.paint]
    exact aux _ _ _ Iff.rfl
  | succ => rfl

def starts (m : Trial b c) : Set (Sample b) :=
  {w | w 0 = fun _ => b.init m.msg}

/-- The cutoff used in the target includes the robust threshold. -/
theorem below (m : Trial b c) : m.η ≤ threshold b.plan.R :=
  ((limit_bounds c b.plan).2.2.2 m.η m.small).1

def rob (m : Trial b c) (n : ℕ) : Ten.Rob (layer u n).S (layer u n).D :=
  scheduledRob b.plan m.pos (below m) n (layer u n).valid

def markedHistory (n : ℕ) (w : Sample b) :=
  Regular (layer u n).L.vacancy (B b.plan.R n) (hist u n w) ∧
  Ten.damage (layer u n).L.bad (hist u n w) = scars b n w

def reliable (m : Trial b c) (n : ℕ) (w : Sample b) :=
  markedHistory u n w ∧ Fourteen.passed (rob u m n) (hist u n w)

def propagate (n : ℕ) (w : Sample b) :=
  Ten.damage (layer u (n+1)).L.bad (hist u (n+1) w) =
    Ten.boot (Eleven.size b.plan.large n) (Eleven.size b.plan.large (n+1))
      (Ten.damage (layer u n).L.bad (hist u n w))

/-- An adjacent damage identity
identifies the next marks with the same
startup stack used by the estimates. -/
theorem carry_scars {n : ℕ} {w : Sample b} (k : markedHistory u n w)
    (a : propagate u n w) :
    Ten.damage (layer u (n+1)).L.bad (hist u (n+1) w) = scars b (n+1) w := by
  rw [a,k.2]
  rfl

end
end Gacs.Paper.SelfOrg
