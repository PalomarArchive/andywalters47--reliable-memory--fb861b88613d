module

public import Gacs.Paper.Uniform.LiveRouteCost

/-! I → §19.5. The symbols after the self text. First the
directory, then the argument bits, then blank stars. The
right endpoint is a wall, including when no stars intervene. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template
open scoped Classical
noncomputable section

def afterText (d : Bits) (o b e n i : ℕ) (held : Bool) : Option Gacs.Paper.Letter :=
  if i < n then
    if i < e then
      if i < b then some (binaryLetter (ink d o i))
      else some (binaryLetter held)
    else some .star
  else none

theorem afterCorrect (f d words : Bits) (n i : ℕ) (bit : Bool)
    (h : 1 + f.length ≤ i)
    (r : 1 + f.length + d.length ≤ i →
      i < 1 + f.length + d.length + words.length →
      bit = Nine.bitAt words (i-(1+f.length+d.length))) :
    afterText d (1+f.length) (1+f.length+d.length) (1+f.length+d.length+words.length)
      n i bit = Eval.symbolAt (Nine.letters (f ++ (d ++ words))) n i := by
  have a : (0 < (i:ℤ) ∧ (i:ℤ) < n) ↔ i < n := by omega
  simp only [Eval.symbolAt,a,afterText]
  by_cases b : i < n
  · rw [ite_eq_left b,ite_eq_left b,Nine.letters,List.getElem?_map,
      show ((i:ℤ)-1).toNat = i-1 by omega,List.getElem?_append_right (by omega),
      show i - 1 - f.length = i - (1 + f.length) by omega]
    by_cases l : i < 1+f.length+d.length
    · have p : i < 1+f.length+d.length+words.length := by omega
      rw [ite_eq_left p,ite_eq_left l,List.getElem?_append_left (by omega),
        ink,ite_eq_left h,List.getElem?_eq_getElem (by omega)]
      rfl
    rw [List.getElem?_append_right (by omega),Nat.sub_sub]
    by_cases e : i < 1+f.length+d.length+words.length
    · rw [ite_eq_left e,ite_eq_right l,r (by omega) e,Nine.bitAt,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [ite_eq_right e,List.getElem?_eq_none (by omega)]
    rfl
  rw [ite_eq_right b,ite_eq_right b]

variable (w : Writer) (z : Sample) (A : ℕ)

theorem fitsReach : (layout w z).reach ≤ (Eval.price w z A).space := by
  rw [exact_size]
  have k := base_length (w.rules calls) (text (w.rules calls) z.F).length z.q
  change _ ≤ lengthBound (w.rules calls) (text (w.rules calls) z.F).length z.q + 1
  omega

theorem before (i : ℕ) (h : 1 ≤ i) (b : i ≤ Boot.P w + Boot.N w) :
    ((Boot.front w)[i-1]?).map binaryLetter =
      Eval.symbolAt (Nine.letters (Eval.input w z A)) (Eval.price w z A).space i := by
  have u : (layout w z).reach ≤ (Eval.price w z A).space := fitsReach w z A
  change 1+(Boot.P w+Boot.N w)+_+_ ≤ _ at u
  have g : 0 < (i:ℤ) ∧ (i:ℤ) < (Eval.price w z A).space := by omega
  have a : i-1 < (Boot.front w).length := by rw [Boot.front_size]; omega
  rw [Eval.symbolAt,ite_eq_left g,Boot.input,Nine.letters,List.getElem?_map,
    show ((i:ℤ)-1).toNat = i-1 by omega,List.getElem?_append_left a,
    List.getElem?_eq_getElem a]
  rfl

theorem beyond (i : ℕ) (bit : Bool) (h : 1+(Boot.P w+Boot.N w) ≤ i)
    (r : (layout w z).base ≤ i → i < (layout w z).reach →
      bit = Nine.bitAt (inputsOf z.triple) (i-(layout w z).base)) :
    afterText (Process.directory z.F) (1+(Boot.P w+Boot.N w))
      (layout w z).base (layout w z).reach (Eval.price w z A).space i bit =
      Eval.symbolAt (Nine.letters (Eval.input w z A)) (Eval.price w z A).space i := by
  have a : (inputsOf z.triple).length = 3*z.q := by
    simp only [inputsOf,List.length_append,List.length_ofFn]; omega
  have k := afterCorrect (Boot.front w) (Process.directory z.F) (inputsOf z.triple)
    (Eval.price w z A).space i bit
  rw [Boot.front_size,a] at k
  rw [Boot.input]
  exact k h r

end
end Gacs.Paper.Uniform.Live.Desk

