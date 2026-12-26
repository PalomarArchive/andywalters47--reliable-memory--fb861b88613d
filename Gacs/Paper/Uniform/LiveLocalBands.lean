module

public import Gacs.Paper.Uniform.LiveLocalWindow

/-! §§18.5,19.3. The packet and the two redundancy bands
can be moved consecutively. The pair of consecutive windows
on the spread high band do not overwrite one another. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {q ℓ z j₀ j₁ j₂ : ℕ} {back : Bool}

variable {L : Place} {k : ℕ}

theorem different (g : Fits s q ℓ z) (j k : ℕ) (back : Bool) :
    (partCopy s q ℓ z j back).src.place ≠ (partCopy s q ℓ z k back).dst.place := by
  have a : 1 < low ℓ := (bankSize g false rfl).1
  have b : 1 < high ℓ := (bankSize g true rfl).1
  have p (i : ℕ) : Slot.box Slot.redun (i != 1) ≤ 1 := by cases (i != 1) <;> decide
  cases back <;> simp only [partCopy,unload,Copy.reverse,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> simp only [lane,reduceCtorEq,ne_eq,Place.bank.injEq] <;>
    first | trivial | (have := p j;have := p k;omega)

theorem other (s : Level) (q ℓ z : ℕ) (back : Bool) (b : j₀ < 3) (e : j₁ < 3)
    (ne : j₀ ≠ j₁) (bound : k < (partCopy s q ℓ z j₀ back).length) :
    let u := partCopy s q ℓ z j₀ back
    let w := partCopy s q ℓ z j₁ back
    offsite w (raw u.dst k) u.dst.place := by
  have diff : low ℓ ≠ high ℓ := by simp [low,high,Mail.equality]
  have sep : Slot.box Slot.redun false ≠ Slot.box Slot.redun true := by decide
  dsimp only
  interval_cases j₀ <;> interval_cases j₁ <;> first | contradiction |
    (cases back <;> simp [partCopy,Copy.reverse,unload,offsite,lane,diff,Ne.symm diff,
      Copy.finish,Copy.into,raw,Place.w,sep,Ne.symm sep] at bound ⊢)
  all_goals omega

theorem window {y : Wave.Triple s} (g : Fits s.next q ℓ z)
    (run : Interval v y n (60*s.next.Q) (fun t => spread s.next q ℓ z t back))
    (e : j₀ < 3) :
    Interval v y (n+j₀*(20*s.next.Q)) (20*s.next.Q)
      ((partCopy s.next q ℓ z j₀ back).run s.next) := by
  apply run.slice
  · have q := Nat.mul_le_mul_right (20*s.next.Q) (show j₀ ≤ 2 by omega)
    omega
  intro t b
  have positive : 0 < 20*s.next.Q := by omega
  have a : (j₀*(20*s.next.Q)+t)/(20*s.next.Q) = j₀ := by
    rw [Nat.mul_comm,Nat.mul_add_div positive,Nat.div_eq_of_lt b,Nat.add_zero]
  have u : (j₀*(20*s.next.Q)+t)%(20*s.next.Q) = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  simp only [spread,a,u,Bool.false_eq_true,false_and,or_false,
    ite_eq_right (not_or.mpr ⟨g.valid.not_ge,e.not_ge⟩)]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

