module

public import Gacs.Paper.Frontier.ReceiptDispatch

/-! §19.4. Track the physical received-state register. Packing preserves its open flag and tag presence on arbitrary words. A stop preserves its whole candidate, since it only selects old stored records or zero. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
variable {s : Level} {z : Latch} {n : ℕ}

def normalize (s : Level) (z : Latch) := (Store.latch s).get ((Store.latch s).put z)

theorem packedLatch (s : Level) (p : Live.Panel) (m : Memory) :
    (Store.load s p (Store.store s m)).latch = normalize s m.latch := by
  rw [Store.load,Nat.mod_eq_of_lt (Store.fits s m)]
  simp only [Store.store,Store.format,Digits.components,Store.strip,Store.replace]
  rfl

theorem marked {α : Type} (d : Digits α) (x : Option α) :
    (d.optional.get (d.optional.put x)).isSome = x.isSome := by
  cases x with
  | none => rfl
  | some x =>
    unfold Digits.optional
    dsimp only
    rw [Bus.low_digit (by decide : 1 < 2)]
    rfl

theorem flag (s : Level) (z : Latch) : (normalize s z).receiving = z.receiving := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.flag.read _ trivial]

theorem presence (s : Level) (z : Latch) (d : Bool) :
    ((normalize s z).port d).age.isSome = (z.port d).age.isSome := by
  simp only [normalize,Store.latch,Digits.via,Digits.components,Digits.pair,Store.heard]
  cases d <;> exact marked _ _

def frozen (s : Level) (n : ℕ) (z : Latch) : Latch :=
  ⟨false,fun j => Live.candidate s .guarded n (z.port j)⟩

theorem freeze (ok : (Store.latch s).ok z) :
    normalize s (frozen s n z) = frozen s n z := by
  apply (Store.latch s).read
  have one (q : Heard) (valid : (Store.heard s).ok q) :
      (Store.heard s).ok (Live.candidate s .guarded n q) := by
    unfold Live.candidate
    split
    · exact ⟨by intro a h;contradiction,trivial,trivial,trivial,Store.holds s 0 (by have := stages s;omega)⟩
    exact valid
  exact ⟨trivial,one _ ok.2.1,one _ ok.2.2⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

