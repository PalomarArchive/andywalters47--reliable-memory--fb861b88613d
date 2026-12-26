module

public import Gacs.Paper.Uniform.LiveParityPair

/-! The accumulator changes once per coefficient pair.
The temporary sum is computed in a separate old-source box so
that no arithmetic tick requires an in-place XOR. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {a b : ℕ}

def sheet (d : ℕ) (x : Trace) (t k : ℕ) : Wire.Row d := fun i => x t i k

theorem changeBy (p : Plays w x t (ticks w) (pair w a b))
    (l : a < w) (r : b < w) (e : i < w) :
    x (t+ticks w) i acc = (x t i acc ^^ ((x t a left && x t b right) && atBit w (a+b) i)) := by
  have valid := available p l r e
  have termAt := p (2*w) (by unfold ticks;omega) i e term (by decide)
  have oldAt := p (2*w) (by unfold ticks;omega) i e acc (by decide)
  have sumAt := p (2*w+1) (by unfold ticks;omega) i e sum (by decide)
  have endAt := p (2*w+2) (by unfold ticks;omega) i e acc (by decide)
  have first : pair w a b (2*w) i = write term (mask w a b i) := by
    unfold pair;split_ifs <;> first | rfl | omega
  have second : pair w a b (2*w+1) i =
      write sum (.xor (none,acc) (none,term)) := by
    unfold pair;split_ifs <;> first | rfl | omega
  have third : pair w a b (2*w+2) i = write acc (.copy (none,sum)) := by
    unfold pair;split_ifs <;> first | rfl | omega
  rw [first,written,masked,valid.1,valid.2.1] at termAt
  rw [first,other _ (by decide : acc ≠ term),actBit,valid.2.2] at oldAt
  rw [second,written,actBit,← Nat.add_assoc] at sumAt
  change x (t+2*w+1+1) i sum =
    (x (t+2*w+1) i acc ^^ x (t+2*w+1) i term) at sumAt
  rw [termAt,oldAt] at sumAt
  rw [third,written,actBit] at endAt
  rw [ticks,show t+(2*w+3) = t+(2*w+2)+1 by omega,endAt]
  change x (t+(2*w+2)) i sum = _
  rwa [show t+(2*w+2) = t+2*w+1+1 by omega]

theorem pairAt (a b : Fin (RS.width d))
    (p : Plays (RS.width d) x t (ticks (RS.width d)) (pair (RS.width d) a b)) :
    sheet d x (t+ticks (RS.width d)) acc =
      Wire.plus (sheet d x t acc)
       (Wire.mask (x t a left && x t b right) (Wire.reduce d (a.val+b.val))) := by
  funext i
  rw [sheet,changeBy p a.isLt b.isLt i.isLt,support]
  rfl


end
end Gacs.Paper.Uniform.Live.Parity

