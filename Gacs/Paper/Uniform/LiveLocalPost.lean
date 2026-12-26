module

public import Gacs.Paper.Uniform.LiveLocalRun

/-! §18.5. Exact post timing at an initial column, a
change of source, or the next slice of the same source. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

scoped instance : LawfulBEq Stamp where
  rfl := by
    intro x
    change instBEqStamp.beq x x = true
    cases x; simp [instBEqStamp.beq]
  eq_of_beq := by
    intro x y e
    change instBEqStamp.beq x y = true at e
    cases x;cases y
    simp [instBEqStamp.beq] at e
    simp;tauto

theorem blank (h : Direct Q c) (j : here Q c i) (f : Letter) (bad : i ≠ src c 0)
    (quiet : f ≠ some (c.make (c.next (loc c i)) c.bottom)) :
    nextStamp c i none none f = none := by
  have q : c.post (loc c i) none f = none := by
    simp only [Copy.post]
    split
    · rfl
    next g =>
      have r := (lead h j (by simpa using g)).2
      simp [r,bad,quiet]
  unfold nextStamp push
  rw [q,Option.getD_none]
  rfl

theorem launch (h : Direct Q c) (u f : Letter) :
    nextStamp c (src c 0) none u f = some (mark c 0) := by
  have b := (sourceRange h h.positive).1
  have e := first h
  have z := (numbers h 0).1
  simp only [nextStamp,push,loc,sourceAddress,Copy.post,b,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,e.1,Bool.true_or,Option.getD_some,Mutation.replace,← e.2,z,made]

theorem sameColumn (h : Direct Q c) (g : d₀+1 < c.length)
    (same : src c (d₀+1) = src c d₀) (u : Letter) :
    nextStamp c (src c (d₀+1)) (some (mark c d₀)) u (some (mark c d₀)) =
      some (mark c (d₀+1)) := by
  have b := (sourceRange h g).1
  have old := sourceEq c same
  obtain ⟨_,w,z⟩ := (changes h g).resolve_right (by omega)
  have num := (numbers h (d₀+1)).1
  unfold nextSlice at z
  simp only [nextStamp,push,loc,sourceAddress,Copy.post,b,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,old.symm,bne_self_eq_false,Bool.false_or,bne_iff_ne,ite_eq_left w,z,num,
    Option.getD_some,Mutation.replace,made]

theorem newColumn (h : Direct Q c) (g : d₀+1 < c.length)
    (diff : src c d₀ = src c (d₀+1)+1) (u : Letter) :
    nextStamp c (src c (d₀+1)) none u (some (mark c d₀)) = some (mark c (d₀+1)) := by
  have b := (sourceRange h g).1
  obtain ⟨_,w,z⟩ := (changes h g).resolve_left (by omega)
  have w₁ := w.symm.trans (numbers h d₀).1
  have z₁ := z.symm.trans (numbers h (d₀+1)).1
  have e : c.next (mark c (d₀+1)).origin = (mark c d₀).origin := by
    unfold src axis at diff
    unfold Copy.next
    cases k : c.travel <;> simp [k] at * <;> omega
  simp only [nextStamp,push,loc,sourceAddress,Copy.post,b,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,e,w₁,z₁,made,beq_self_eq_true,Bool.or_true,Option.getD_some,Mutation.replace]

theorem noEarly (h : Direct Q c) (g : d₀+1 < c.length)
    (e : i < src c (d₀+1)) (ahead : src c d₀ ≤ i+1) (x : ℕ) :
    some (mark c d₀) ≠ some (c.make x c.bottom) := by
  intro eq
  have b := congrArg c.sourceIndex (Option.some.inj eq)
  rw [bottomIndex h] at b
  have k := changes h g
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

