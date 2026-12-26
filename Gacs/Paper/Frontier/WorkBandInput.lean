module

public import Gacs.Paper.Frontier.WorkBandFormat
public import Gacs.Paper.Frontier.WorkBandProbe
public import Gacs.Paper.Uniform.ScalarUpper

/-! §19.5. The actual upper words use a singleton packet alphabet.
A full-width view for the existing loader has exactly the same input
bits, tape size and argument addresses. No validity condition is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


def widenWord (s : Level) (a : Upper.Sizes) (x : Upper.Raw s (WidthZero.thin a)) :
    Upper.Raw s a :=
  (x.1,x.2.1,(a.bus s).join (((WidthZero.thin a).bus s).utilityOfAux x.2.2) (fun _ _ => false))

def widen (s : Level) (a : Upper.Sizes) (x : Ten.Input (Upper.Raw s (WidthZero.thin a))) :
    Ten.Input (Upper.Raw s a) :=
  ⟨widenWord s a x.center,fun j => widenWord s a (x.side j),x.adjacent⟩

theorem sameWord (s : Level) (a : Upper.Sizes) (x : Upper.Raw s (WidthZero.thin a))
    (adj : Bool → Bool) :
    Upper.load s a (widenWord s a x) adj = Upper.load s (WidthZero.thin a) x adj := by
  have e : (a.bus s).utilityOfAux (widenWord s a x).2.2 =
      ((WidthZero.thin a).bus s).utilityOfAux x.2.2 :=
    WidthZero.leftPart (a.bus s) _ (fun _ _ => false)
  simp only [Upper.load,Uniform.Bus.load,e]
  rfl

def message (P : Tower) (n : ℕ) (x : Ten.Input (P.floor (n+1)).S) : Sample :=
  ⟨P.lev n,Physical.slots (P.lev n),widen (P.lev n) (Physical.slots (P.lev n)) x⟩

theorem triple (x : Ten.Input (P.floor (n+1)).S) :
    (message P n x).triple = Upper.triple (P.lev n) (P.slots n) x := by
  unfold message Sample.triple Upper.triple
  simp only [widen,sameWord]
  rfl

def geometry (P : Tower) (n : ℕ) := Physical.geometry (P.lev n) P.program.rules

variable (same : P.program.rules = (machine v).rules Template.calls)
include same

theorem sizeOfInput (x : Ten.Input (P.floor (n+1)).S) :
    geometry P n = layout (machine v) (message P n x) := by
  have h := exact_size (machine v) (message P n x)
  have r : (layout (machine v) (message P n x)).reach = (geometry P n).reach := by
    rw [h,geometry,Physical.geometry,Physical.headBits,List.length_append,same]
    rfl
  unfold Geometry.reach at r
  have w : (message P n x).q = (geometry P n).word := rfl
  have a : (layout (machine v) (message P n x)).word = (geometry P n).word := w
  have b := Nat.add_right_cancel (show (layout (machine v) (message P n x)).base +
      3*(geometry P n).word = (geometry P n).base + 3*(geometry P n).word by rw [← r,a])
  exact congrArg (fun t => Geometry.mk t (geometry P n).stem (geometry P n).word) b.symm

theorem coded (x : Ten.Input (P.floor (n+1)).S) (A : ℕ) :
    Eval.input (machine v) (message P n x) A =
      Physical.headBits (P.lev n) P.program.rules ++ Nine.inputsOf
        (Upper.triple (P.lev n) (P.slots n) x) := by
  rw [Eval.input,Nine.formInput,triple,Physical.headBits,same,List.append_assoc]
  rfl

theorem priced (x : Ten.Input (P.floor (n+1)).S) (A : ℕ) :
    (Eval.price (machine v) (message P n x) A).space = Physical.space (P.lev n) P.program.rules := by
  rw [same];rfl

end
end Gacs.Paper.Frontier.WorkBand
