module

public import Gacs.Paper.S14.FirstPurge

/-! Scope of the obstruction when the germ fields
restart afresh each time. This is the synchronous
startup projection. No conclusion about arbitrary
robust trajectories or an asynchronous schedule. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (r : Time) (w : ℕ → ℤ → WithWait s)

def sleepers (line : ℤ → WithWait s) := ∀ z, (line z).kind = .latent

def startsFrom (x y : WithWait s) :=
  y.toHead = germ x.toHead ∧ mortality y = fresh p₁ ∧
    y.marchWait = loaded p₁ ∧ ∀ j, y.wish j ≠ .germ

def rowRules :=
  (∀ t, sleepers (w t) → ∀ z, startsFrom (w t z) (w (t+1) z)) ∧
    ∀ t z, quiet (atSeed (w t) z) r → projected r (w t) z (w (t+1) z)

/-- Following the startup and quiet-step clauses
is possible for any coin sequence. This witnesses
only the stated projection. -/
theorem realizable (v : ℤ → WithWait s) (coins : ℕ → ℤ → Bool) :
    ∃ z, z 0 = v ∧ rowRules r z ∧
      ∀ t p, quiet (atSeed (z t) p) r →
        (z (t+1) p).dominant = passDominant (atSeed (z t) p) (coins t p) := by
  let update (t : ℕ) (a : ℤ → WithWait s) (p : ℤ) : WithWait s :=
    if sleepers a then
      {(a p) with
        toHead := germ (a p).toHead
        dying := {(a p).dying with self := false}
        deathWait := loaded p₁
        marchWait := loaded p₁
        wish := fun _ => .latent}
    else (projectible r a p (coins t p)).choose
  let z := Nat.rec (motive := fun _ => ℤ → WithWait s) v update
  have b : ∀ t p, quiet (atSeed (z t) p) r →
      projected r (z t) p (z (t+1) p) ∧
        (z (t+1) p).dominant = passDominant (atSeed (z t) p) (coins t p) := by
    intro t p c
    have h : ¬sleepers (z t) := fun h => by
      have y : (z t p).kind = .germ := c.1
      rw [h p] at y; contradiction
    have e : z (t+1) p = update t (z t) p := rfl
    rw [e,show update t (z t) p = _ from ite_eq_right h]
    exact (projectible r (z t) p (coins t p)).choose_spec
  refine ⟨z,rfl,⟨?_,fun t p c => (b t p c).1⟩,fun t p c => (b t p c).2⟩
  intro t h p
  have e : z (t+1) p = update t (z t) p := rfl
  rw [e]
  simp [startsFrom,update,h,mortality,fresh]

/-- Each synchronized latent row is followed by
264 quiet germ rows, and another synchronized latent
row, when the listed fresh projections are repeated. -/
theorem comes_back (h : rowRules r w) (t : ℕ) (a : sleepers (w t)) :
    sleepers (w (t+265)) ∧
      ∀ i < 264, ∀ p, inGerm i (w (t+1+i) p) ∧ quiet (atSeed (w (t+1+i)) p) r := by
  have b := first_purge r (fun n => w (t+1+n)) (fun z => by
    obtain ⟨m,j,k,c⟩ := h.1 t a z
    exact at_start _ _ m j k c) (fun n _ => h.2 (t+1+n))
  exact ⟨b.2,b.1⟩

/-- No combination of random bits on the quiet
synchronous projection produces a member or even
a germ expansion. The projection explicitly requires
a fresh timer restart on every latent row. -/
theorem repeats (h : rowRules r w) (a : sleepers (w 0)) (t : ℕ) (p : ℤ) :
    (w t p).kind = .latent ∨
    ((w t p).kind = .germ ∧ ∀ j, gOffer (w t p).toSprout r j ≠ some .germ) := by
  have b : ∀ n, sleepers (w (265*n)) := by
    intro n
    induction n with
    | zero => exact a
    | succ n ih => rw [Nat.mul_succ]; exact (comes_back r w h _ ih).1
  let n := t/265
  by_cases e : t = 265*n
  · left; rw [e]; exact b n p
  · let i := t-265*n-1
    have l : i < 264 := by dsimp [i,n]; omega
    have f : t = 265*n+1+i := by dsimp [i,n] at *; omega
    have g := (comes_back r w h _ (b n)).2 i l p
    right; rw [f]
    exact ⟨g.1.1,fun j => (g.2.2.2.2 j).1⟩

end
end Gacs.Paper.Fourteen
