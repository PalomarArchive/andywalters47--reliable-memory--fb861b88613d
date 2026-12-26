module

public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.Frontier.BirthShape

/-! §19.13. In the packed latent control, changing the common
color from false to true can only turn digits on. Thus each
systematic digit is a constant or a direct copy of address zero. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftDigits
open Twelve
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {m n : ℕ}

def grows (x y : Word n) := ∀ i, x i = true → y i = true

theorem same (x : Word n) : grows x x := fun _ r => r

theorem more : grows (Binary.bit.put false) (Binary.bit.put true) :=
  fun _ _ => rfl

theorem pair {x y : Word m} {a b : Word n} (p : grows x y) (q : grows a b) :
    grows (Fin.append x a) (Fin.append y b) := by
  intro i
  refine Fin.addCases (m:=m) (n:=n) ?_ ?_ i
  · intro h;simp only [Fin.append_left];exact p _
  intro h;simp only [Fin.append_right];exact q _

set_option maxHeartbeats 1000000 in
theorem latent (s : Level) :
    grows (Binary.code (Control.Natal.print s false)) (Binary.code (Control.Natal.print s true)) := by
  simp only [Binary.code,Binary.record,Binary.via,Binary.pair,Binary.cell,
    Binary.localData,Binary.head,Binary.result,Binary.width]
  exact pair (pair (pair (same _) (pair (same _) (pair (same _) (pair more (same _))))) (same _))
    (same _)

def bit (s : Level) (i : ℕ) (b : Bool) :=
  Upper.readBit (Binary.code (Control.Natal.print s b)) i

theorem ordered (s : Level) (i : ℕ) : bit s i false = true → bit s i true = true := by
  unfold bit Upper.readBit
  split
  · exact latent s _
  exact id

theorem choose (s : Level) (i : ℕ) (b : Bool) :
    (if bit s i false then true else if bit s i true then b else false) = bit s i b := by
  have h := ordered s i
  cases b <;> cases p : bit s i false <;> cases q : bit s i true <;> simp_all

end
end Gacs.Paper.Frontier.Start.LiftDigits
