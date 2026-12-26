module

public import Gacs.Paper.Uniform.LiveLocalPath

/-! §18.5. Successive physical origins and destinations,
including the changes of slice within one sender. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

private theorem increment (a w : ℕ) (q : 0 < w) :
    ((a+1)/w = a/w ∧ (a+1)%w = a%w+1) ∨
    ((a+1)/w = a/w+1 ∧ a%w = w-1 ∧ (a+1)%w = 0) := by
  have r := Nat.div_add_mod' (a+1) w
  have t := Nat.div_add_mod' a w
  rw [Nat.succ_div,Nat.add_mul] at r
  rw [Nat.succ_div]
  have := Nat.mod_lt a q
  split
  next h =>
    rw [ite_eq_left h,Nat.one_mul] at r
    exact Or.inr ⟨rfl,by omega,by omega⟩
  rename_i h
  rw [ite_eq_right h,Nat.zero_mul] at r
  exact Or.inl ⟨rfl,by omega⟩

private theorem lastSlice (h : Extent n Q w) (p : 0 < n) :
    raw w (n-1) = w.start+n/w.place.w-1 ∧ (n-1)%w.place.w = w.place.w-1 := by
  have a := increment (n-1) _ h.pos
  rw [Nat.sub_add_cancel p,Nat.mod_eq_zero_of_dvd h.divides] at a
  rcases a with a|a
  · omega
  exact ⟨by unfold raw;rw [a.1,← Nat.add_assoc];rfl,a.2.1⟩

theorem spacing (g : d₀+1 < c.length) (p : 0 < w.place.w) :
    axis c.travel (raw w (piece c (d₀+1))) ≤ axis c.travel (raw w (piece c d₀)) ∧
    axis c.travel (raw w (piece c d₀)) ≤ axis c.travel (raw w (piece c (d₀+1))) + 1 := by
  unfold axis raw piece
  cases f : c.travel
  · have a := increment d₀ _ p
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  have a := increment (c.length-1-(d₀+1)) _ p
  rw [show c.length-1-(d₀+1)+1=c.length-1-d₀ by omega] at a
  simp only [↓reduceIte]
  omega

theorem adjacent (h : Direct Q c) (g : d₀+1 < c.length) :
    (src c (d₀+1) ≤ src c d₀ ∧ src c d₀ ≤ src c (d₀+1)+1) ∧
    (dst c (d₀+1) ≤ dst c d₀ ∧ dst c d₀ ≤ dst c (d₀+1)+1) :=
  ⟨spacing (w:=c.src) g h.left.pos,spacing (w:=c.dst) g h.right.pos⟩

def nextSlice (c : Copy) (d : ℕ) :=
  if c.travel then c.sourceIndex (mark c d)-1 else c.sourceIndex (mark c d)+1

theorem changes (h : Direct Q c) (g : d₀+1 < c.length) :
    (src c (d₀+1) = src c d₀ ∧ c.sourceIndex (mark c d₀) ≠ c.bottom ∧
      nextSlice c d₀ = c.sourceIndex (mark c (d₀+1))) ∨
    (src c d₀ = src c (d₀+1)+1 ∧ c.sourceIndex (mark c d₀) = c.bottom ∧
      c.sourceIndex (mark c (d₀+1)) = c.top) := by
  unfold nextSlice
  rw [(numbers h _).1,(numbers h _).1]
  have v := h.left.pos
  unfold src axis mark piece raw Copy.top Copy.bottom
  cases f : c.travel
  · have a := increment d₀ _ v
    have p := Nat.mod_lt (d₀+1) v
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  have a := increment (c.length-1-(d₀+1)) _ v
  rw [show c.length-1-(d₀+1)+1=c.length-1-d₀ by omega] at a
  simp only [↓reduceIte]
  omega

theorem first (h : Direct Q c) :
    c.first (mark c 0).origin = true ∧ c.sourceIndex (mark c 0) = c.top := by
  rw [(numbers h _).1]
  unfold Copy.first Copy.top mark piece Copy.out
  cases f : c.travel
  · simp [raw,Nat.zero_mod]
  have a := lastSlice h.left h.positive
  simp [a]

theorem sourceAddress (c : Copy) (d : ℕ) :
    (axis c.travel (src c d)).toNat = (mark c d).origin := by
  rw [src,axis_twice];rfl

theorem targetAddress (c : Copy) (d : ℕ) :
    (axis c.travel (dst c d)).toNat = (mark c d).target := by
  rw [dst,axis_twice];rfl

theorem sourceEq (c : Copy) (h : src c d₀ = src c d₁) :
    (mark c d₀).origin = (mark c d₁).origin := by
  rw [← sourceAddress,← sourceAddress c d₁,h]

theorem stamps (h : Direct Q c) (g : d₀+1 < c.length) :
    Live.ordered c.travel (some (mark c (d₀+1))) (some (mark c d₀)) = true ∧
    Live.ordered (!c.travel) (some (mark c d₀)) (some (mark c (d₀+1))) = true := by
  have a := adjacent h g
  unfold src dst axis at a
  simp only [Live.ordered,Live.near]
  cases f : c.travel <;> simp [f] at * <;> omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

