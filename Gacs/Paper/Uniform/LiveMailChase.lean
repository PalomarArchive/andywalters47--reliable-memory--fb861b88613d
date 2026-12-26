module

public import Gacs.Paper.Uniform.LiveMailBits

/-! §18.1 → 19.4. Recover the actual untruncated assignment
from the stamped sweeps. A successful new post starts here.
A successful move uses the very bank that supplied the letter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

variable {u : Ten.Input Card} {k l : Bool} {f : Field} {z : Stamp} {n : ℕ}

private theorem move_cases :
    let m := Live.move s .guarded u k l f
    m = .clear ∨ m = .keep ∨
      ∃ a, (incoming s u k l f).letter = some a ∧ m = .move a (incoming s u k l f).bank := by
  unfold Live.move
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · cases (incoming s u k l f).letter
    · exact Or.inl rfl
    exact Or.inr (Or.inr ⟨_,rfl,rfl⟩)
  exact Or.inr (Or.inl rfl)

private theorem post_cases :
    let m := Live.post s .guarded u k f
    m = none ∨ m = some .clear ∨ m = some (.post (Live.issued u.center.here f)) ∨ m = some .keep := by
  unfold Live.post
  dsimp only
  split
  · exact Or.inl rfl
  split <;> split_ifs <;> simp

theorem startsHere (g : Live.edit s .guarded u k l f = .post z) :
    l = false ∧ z = Live.issued u.center.here f := by
  cases l <;> simp only [Live.edit,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at g
  · rcases post_cases (s:=s) (u:=u) (k:=k) (f:=f) with y|y|y|y <;> rw [y] at g
    · rcases move_cases (s:=s) (u:=u) (k:=k) (l:=false) (f:=f) with b|b|⟨a,_,b⟩ <;>
        simp [b] at g
    · contradiction
    · simp at g
      exact ⟨rfl,g.symm⟩
    contradiction
  rcases move_cases (s:=s) (u:=u) (k:=k) (l:=true) (f:=f) with b|b|⟨a,_,b⟩ <;>
    simp [b] at g

theorem movedFrom (g : Live.edit s .guarded u k l f = .move z n) :
    (incoming s u k l f).letter = some z ∧ n = (incoming s u k l f).bank := by
  have m : Live.move s .guarded u k l f = .move z n := by
    cases l
    · simp only [Live.edit,Bool.not_false,↓reduceIte] at g
      rcases post_cases (s:=s) (u:=u) (k:=k) (f:=f) with y|y|y|y <;> rw [y] at g
      · exact g
      · contradiction
      · contradiction
      contradiction
    exact g
  rcases move_cases (s:=s) (u:=u) (k:=k) (l:=l) (f:=f) with b|b|⟨a,h,b⟩ <;>
    rw [b] at m <;> try contradiction
  cases m
  exact ⟨h,rfl⟩


end
end Gacs.Paper.Uniform.Live.Desk.Wave

