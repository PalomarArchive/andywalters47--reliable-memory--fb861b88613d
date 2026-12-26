module

public import Gacs.Paper.Uniform.LiveDrainTail

/-! §18.1–3. Normalize the visible Move-mail and Post-mail guards. A terminal message holds if a fresh copy from behind has already reached its own target. Neither this recurrence nor the local handshakes post outside the enabled set. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


def ready (q i : ℤ) (x : Lane) := ∀ a, x (i-1) = some a → i ≤ q+a.home

/-- One hold at the leading sender through an acknowledged gap.
Use the sender's actual local age on this call; a stale mark beyond
the two-Q allowance never gains permission. -/
def reserve (q i : ℤ) (x : Lane) (e : ℤ → Prop) (w : ℤ → ℕ × Bool) (a : Token) :=
  i+1 = q ∧ e i ∧ a.home ≠ 0 ∧ x (i-1) = none ∧ x (i+1) = some a ∧
  (w i).1 ≤ a.time + 2*q.toNat ∧ a.time ≤ (w i).1 + 2*q.toNat

def next (q : ℤ) (x : Lane) (e : ℤ → Prop) (w : ℤ → ℕ × Bool) (i : ℤ) : Option Token :=
  if 0 ≤ i ∧ i < 2*q then
    match x i with
    | none =>
      if i < q ∧ e i ∧ signal q i x then some ⟨i,(w i).1,(w i).2⟩
      else if ready q i x then x (i-1) else none
    | some a =>
      if reserve q i x e w a then some a
      else if ready q i x ∧ (x (i+1) = some a ∨ i = q+a.home) then x (i-1)
      else some a
  else none

namespace Coherent
variable {q i : ℤ} {x y : Lane} {a b c : Token} {e e' : ℤ → Prop}
variable {w : ℤ → ℕ × Bool} (h : Coherent q x e)
include h

theorem failed (m : x i = some a) (bad : ¬ready q i x) :
    i = q+a.home ∧ x (i-1) ≠ none := by
  unfold ready at bad
  push Not at bad
  obtain ⟨b,z,v⟩ := bad
  have f := h.behind m z
  have y := (h.span m).coming
  have u := (h.span z).coming
  refine ⟨?_,by rw [z];simp⟩
  rcases f with rfl|f <;> omega

theorem keep (m : x i = some a) (early : i < q+a.home)
    (b : x (i+1) ≠ some a) : next q x e w i = some a := by
  simp [next,(h.span m).range,m,b,early.ne]

theorem shift (m : x (i-1) = some a) (early : i ≤ q+a.home) :
    next q x e w i = some a := by
  have v := h.span m
  have rng : 0 ≤ i ∧ i < 2*q := by have := v.range;have := v.stop;omega
  have ok : ready q i x := by
    intro b y
    rw [m] at y
    exact Option.some.inj y ▸ early
  cases u : x i with
  | none =>
    have le : ¬ i < q := fun b => h.whole m (by omega) (by simpa only [sub_add_cancel] using u)
    simp [next,rng,u,le,ok,m]
  | some b =>
    by_cases a' : x (i+1) = some b ∨ i = q+b.home
    · have notHeld : ¬ reserve q i x e w b := fun c => by rw [c.2.2.2.1] at m; contradiction
      rw [next,ite_eq_left rng,u]
      simp only [notHeld,↓reduceIte]
      exact (ite_eq_left (And.intro ok a')).trans m
    have y := (h.span u).coming
    have ne : x (i+1) ≠ some b := mt Or.inl a'
    have z : i < q + b.home := lt_of_le_of_ne y (mt Or.inr a')
    obtain q'|q' := h.backed u z ne
    · rw [q'.1] at m;contradiction
    exact (h.keep u z ne).trans (q'.symm.trans m)

theorem byPost (u : next q x e w i = some a) : Cause q i x e a := by
  rw [next] at u
  split at u
  next r =>
    cases m : x i with
    | none =>
      rw [m] at u
      dsimp only at u
      split at u
      next on =>
        cases u
        exact .inr (.inl ⟨m,rfl,r.1,on.1,on.2.1,on.2.2⟩)
      split at u
      next b => exact .inl ⟨u,b _ u⟩
      contradiction
    | some b =>
      rw [m] at u
      dsimp only at u
      split at u
      next c =>
        have eq := Option.some.inj u
        subst a
        exact .inr (.inr (.inl ⟨m,.inr ⟨c.1,c.2.1,c.2.2.2.1,c.2.2.2.2.1⟩⟩))
      split at u
      next l => exact .inl ⟨u,l.1 _ u⟩
      next l =>
        have eq := Option.some.inj u
        subst a
        by_cases ok : ready q i x
        · have off : x (i+1) ≠ some b ∧ i ≠ q+b.home := not_or.mp (fun y => l ⟨ok,y⟩)
          rcases h.backed m (lt_of_le_of_ne (h.span m).coming off.2) off.1 with q'|q'
          · exact .inr (.inr (.inl ⟨m,.inl ⟨q'.2,off.1⟩⟩))
          · exact .inl ⟨q',(h.span m).coming⟩
        exact .inr (.inr (.inr ⟨m,h.failed m ok⟩))
  contradiction

theorem pass (w : ℤ → ℕ × Bool) : Pass q x (next q x e w) e := by
  constructor
  · intro i a m lo
    apply h.shift (by rw [add_sub_cancel_right];exact m) (by omega)
  · exact h.keep
  · exact h.byPost
  intro i a l r on off mail b
  have hit : signal q i x := Or.inr ⟨_,mail,b⟩
  simp [next,l,show i < 2*q by omega,off,on,hit,show i<q by omega]
end Coherent


end
end Gacs.Paper.Uniform.Live.Mail.Drain



