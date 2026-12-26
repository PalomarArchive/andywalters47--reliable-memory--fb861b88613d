module

public import Gacs.Paper.Uniform.LiveLocalRelease

/-! §18.5. The second tick of a packet is held before its
target. At a target shared by successive slices it may instead
clear if the old mail beyond the target is incompatible. The
receiver has already read the first occurrence. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def Trail (c : Copy) (d : ℕ) (i : ℤ) (o f : Letter) :=
  (o = none ∨ o = some (mark c d)) ∧
    (i < dst c d → o = some (mark c d)) ∧
    (i = dst c d → c.disjoint = true → o = some (mark c d) →
      Live.ordered c.travel o f = true)

theorem holdNext (j : here Q c i) (e : i < dst c d₀) (u f : Letter)
    (changed : some (mark c d₀) ≠ f)
    (ok : Live.ordered c.travel (some (mark c d₀)) f = true) :
    nextStamp c i (some (mark c d₀)) u f = some (mark c d₀) := by
  have skip : c.post (loc c i) (some (mark c d₀)) f = none := by
    simp [Copy.post,changed]
  have b : axis c.travel (mark c d₀).target ≠ i := e.ne'
  have w : Copy.vacant (some (mark c d₀)) (loc c i) f = false := by
    simp [Copy.vacant,targeted j,b,changed]
  have done := fitsAt j e.le
  unfold fitsHere at done
  simp [nextStamp,push,skip,Copy.move,done,w,ok,Mutation.replace]

theorem halted (h : Direct Q c) (g : d₀ < c.length) (j : here Q c i) (e : i = dst c d₀)
    (f : Letter) :
    nextStamp c i (some (mark c d₀)) (some (mark c d₀)) f =
      if Live.ordered c.travel (some (mark c d₀)) f then some (mark c d₀) else none := by
  have ne : (mark c d₀).origin ≠ loc c i := by
    intro eq
    have b := (indexed c _).mp eq
    rw [plain j] at b
    have := goes h g
    omega
  have done := fitsAt j e.le
  unfold fitsHere at done
  have target : axis c.travel (mark c d₀).target = i := e.symm
  have skip : c.post (loc c i) (some (mark c d₀)) f = none := by simp [Copy.post,ne]
  have k : Live.ordered (!c.travel) (some (mark c d₀)) (some (mark c d₀)) = true := by
    cases c.travel <;> simp [Live.ordered,Live.near]
  have goal : Copy.vacant (some (mark c d₀)) (loc c i) f = true := by
    simp [Copy.vacant,targeted j,target]
  cases l : Live.ordered c.travel (some (mark c d₀)) f <;>
    simp [nextStamp,push,skip,Copy.move,done,l,k,goal,Mutation.replace]

theorem recedes (h : Run Q N c r) (g : d₀ < c.length) (e : i = dst c d₀)
    (sep : c.disjoint = true) (b : t < N) (z : r t i = some (mark c d₀)) :
    r (t+1) (i+1) = none ∨ r (t+1) (i+1) = r t (i+1) := by
  by_cases j : here Q c (i+1)
  · have no := beyond h.direct g sep j (by omega)
    have off : fitsHere c (i+1) (some (mark c d₀)) = false :=
      (fits_at j _).trans (decide_eq_false (show ¬i+1 ≤ dst c d₀ by omega))
    unfold fitsHere at off
    rw [h.day _ b _ j,add_sub_cancel_right,z]
    simp only [nextStamp,push,Copy.post,no,Bool.not_false,↓reduceIte,Option.getD_none,
      Copy.move,off,Bool.and_false,Bool.false_and,Bool.false_eq_true]
    split <;> simp [Mutation.replace]
  exact Or.inl (h.outside _ _ j)

theorem lastTrail (h : Run Q N c r) (g : d₀ < c.length) (j : here Q c i) (e : i = dst c d₀)
    (b : t < N) (z : r t i = some (mark c d₀)) (u : r t (i-1) = some (mark c d₀)) :
    Trail c d₀ i (r (t+1) i) (r (t+1) (i+1)) := by
  rw [h.day _ b _ j,z,u,halted h.direct g j e]
  split
  next a =>
    refine ⟨Or.inr rfl,fun _ => rfl,fun _ sep _ => ?_⟩
    rcases recedes h g e sep b z with w|w
    · rw [w];rfl
    rw [w];exact a
  exact ⟨Or.inl rfl,fun f => (f.ne e).elim,fun _ _ w => by contradiction⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

