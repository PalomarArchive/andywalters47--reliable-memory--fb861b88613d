module

public import Gacs.Paper.Uniform.LiveRecoverStripe

/-! §19.5. The erased scalar stripe has zero information under the very decoder used by the reader, without a premise on the issuing letter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

variable {n d : ℕ}
theorem bitsBlank (d : ℕ) : RS.bits d 0 = fun _ => false := by
  rw [RS.zero_bits]
  funext i
  exact Nat.zero_testBit _

theorem blankEncode (room : n + 2*4 + 1 ≤ 2^RS.width d) :
    (RS.binaryCode (n:=n) (t:=4) d room).encode (fun _ _ => false) = fun _ _ => false := by
  change RS.bits d ∘ transmit (n:=n) (t:=4) (binaryPoints d room)
    ((RS.bits d).symm ∘ fun _ _ => false) = _
  have e : ((RS.bits d).symm ∘ fun _ : Fin n => fun _ => false) = fun _ => 0 := by
    funext i
    rw [Function.comp_apply,← bitsBlank d,Equiv.symm_apply_apply]
  rw [e,transmit]
  have h : parity (n:=n) (t:=4) (binaryPoints d room) (fun _ => 0) = fun _ => 0 := by
    rw [parity]
    have m : ∀ (k : ℕ) (P : Points (BinaryField d) k) j, moment P (fun _ => 0) j = 0 := by
      intro k P j
      simp [moment]
    simpa only [m,neg_zero] using solve_recovers (parityPoints (n:=n) (t:=4) (binaryPoints d room))
      (fun _ => 0)
  rw [h]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Function.comp_apply,Fin.append_left,bitsBlank]
  rw [Function.comp_apply,Fin.append_right,bitsBlank]

theorem blankDecode (room : n + 2*4 + 1 ≤ 2^RS.width d) :
    RS.Wire.decode (n:=n) (t:=4) (d:=d) (fun _ _ => false) = fun _ _ => false := by
  rw [RS.Wire.decode_exact room]
  exact (congrArg (RS.binaryCode (n:=n) (t:=4) d room).decode (blankEncode room).symm).trans
    ((RS.binaryCode (n:=n) (t:=4) d room).inverse _)

end
end Gacs.Paper.Uniform.Live.Recover

