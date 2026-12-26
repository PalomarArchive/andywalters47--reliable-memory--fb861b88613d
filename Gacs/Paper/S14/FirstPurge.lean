module

public import Gacs.Paper.S14.SeedRow

/-! Purge before the first proposed expansion.
The projection is stated explicitly. In particular
no Heal-sync or out-of-turn Finish write is assumed
to override March in the early germ. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (r : Time) (line : ℤ → WithWait s) (p : ℤ)

def projected (y : WithWait s) : Prop :=
  let u := atSeed line p
  let a := basis (onActors u)
  let x := line p
  let z := march a x.marchWait
  let t := mortality x
  match next t with
  | none => y.kind = (kill a.center).kind
  | some b =>
    y.kind = x.kind ∧ y.addr = x.addr ∧ y.age = z.1.age ∧
    y.marchWait = z.2 ∧ mortality y = b ∧
    ∀ j, y.wish j = (gOffer x.toSprout r j).getD (x.wish j)

/-- These projections always allow a successor,
including any supplied random bit for Pass-dominant.
This says nothing about omitted fields or rules. -/
theorem projectible (rand : Bool) :
    ∃ y, projected r line p y ∧ y.dominant = passDominant (atSeed line p) rand := by
  let x := line p
  let u := atSeed line p
  let z := march (basis (onActors u)) x.marchWait
  let m := passDominant u rand
  unfold projected
  dsimp only
  cases h : next (mortality (line p)) with
  | none => exact ⟨{x with kind := .latent, dominant := m},rfl,rfl⟩
  | some t =>
    exact ⟨{x with
        age := z.1.age, marchWait := z.2,
        dying := {x.dying with self := t.dying}, deathWait := t.wait,
        wish := fun j => (gOffer x.toSprout r j).getD (x.wish j), dominant := m},
      ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩

/-- A single synchronized step in the first
Purge either preserves the germ and its countdown
or makes the whole row latent on the last call. -/
theorem early_step (n : ℕ) (l : n < 2*p₁)
    (h : ∀ z, inGerm n (line z)) (y : WithWait s)
    (step : quiet (atSeed line p) r → projected r line p y) :
    (n+1 = 2*p₁ ∧ y.kind = .latent) ∨
      (n+1 < 2*p₁ ∧ inGerm (n+1) y) := by
  have q := has_purge r n l line h p
  have b := step q
  have c := h p
  unfold projected at b
  dsimp only at b
  rcases c with ⟨k,a,m,w,d,t⟩
  cases f : next (mortality (line p)) with
  | none =>
    have z := ((last _ (by decide : 0 < p₁)).1.mp f)
    rw [f] at b
    exact Or.inl ⟨by omega,b⟩
  | some z =>
    rw [f] at b
    have e := drops _ (by decide) f
    have g := (range z (by decide)).1
    obtain ⟨y₁,y₂,y₃,y₄,y₅,y₆⟩ := b
    refine Or.inr ⟨by omega,y₁.trans k,y₂.symm ▸ a,?_,?_,?_,?_⟩
    · rw [y₃,w]
      exact march_limit _ _ m
    · rw [y₄,w]; rfl
    · rw [y₅]; omega
    · intro j
      have v := (q.2.2.2 j).1
      change gOffer (line p).toSprout r j ≠ some .germ at v
      rw [y₆]
      cases o : gOffer (line p).toSprout r j with
      | none => exact t j
      | some d => exact fun a' => v (o.trans (congrArg some a'))

variable (w : ℕ → ℤ → WithWait s)

def earlyProjection :=
  ∀ n, n < 2*p₁ → ∀ p, quiet (atSeed (w n) p) r → projected r (w n) p (w (n+1) p)

/-- Under these precise projection hypotheses,
from a centered fresh row, every site first goes
through 264 germ observations with no outgoing
Germ proposal, and all are then latent together.
This is a guard and delay test of the written rules,
independent of the random choices. -/
theorem first_purge (h : ∀ z, inGerm 0 (w 0 z)) (a : earlyProjection r w) :
    (∀ n < 264, ∀ p, inGerm n (w n p) ∧ quiet (atSeed (w n) p) r) ∧
      ∀ p, (w 264 p).kind = .latent := by
  have t : 2*p₁ = 264 := by decide
  have f : ∀ n < 264, ∀ z, inGerm n (w n z) := by
    intro n
    induction n with
    | zero => exact fun _ => h
    | succ n ih =>
      intro l z
      exact ((early_step r (w n) z n (by omega) (ih (by omega))
        _ (a _ (by omega) z)).resolve_left (fun e => by omega)).2
  refine ⟨fun n l p => ⟨f n l p,has_purge r n (by omega) (w n) (f n l) p⟩,fun p => ?_⟩
  exact ((early_step r (w 263) p 263 (by decide) (f 263 (by decide))
    _ (a _ (by decide) p)).resolve_right (fun e => by omega)).2

end
end Gacs.Paper.Fourteen
