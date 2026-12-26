module

public import Gacs.Paper.Wide.Links

/-! I → F. Executable command round trip, with the actual branch bit and arbitrary old-input instructions for every box. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

open Twenty

variable {b : Bus s} {x : Word b.count} (put get : Option (Piece s × Box s))
  (move : Box s → Option (Bool × Box s)) (ops : Box s → LaneOp s) (branch : Bool)

theorem word_width (b : Bus s) :
    b.orderBits = 2+(copyBits s+(copyBits s+
      (mailCount s*moveBits s+mailCount s*gateBits s))) := by
  unfold orderBits
  ring

theorem active_form :
    encodeOrder (s := s) put get move ops + branch.toNat =
    2+branch.toNat + 2^2*(putPair (s := s) put+2^copyBits s*
      (putPair (s := s) get+2^copyBits s*
      (packFields (moveBits s) (fun j => putMove (s := s) (move j))+
      2^(mailCount s*moveBits s)*packFields (gateBits s) (fun j => putGate (ops j))))) := by
  unfold encodeOrder gateBits
  rw [Nat.add_right_comm]
  rfl

theorem active_fits (b : Bus s) :
    encodeOrder (s := s) put get move ops + branch.toNat < 2^b.orderBits := by
  rw [word_width,active_form,pow_add,pow_add,pow_add,pow_add]
  apply digit_fits (show 2+branch.toNat < 2^2 by cases branch <;> decide)
  apply digit_fits (putPair_fits put)
  apply digit_fits (putPair_fits get)
  exact digit_fits (pack_fits _ (fun i => putMove_fits (move i)))
    (pack_fits _ (fun i => putGate_fits (ops i)))

/-- The high tag enables updates. The low tag records the branch but
cannot change the transmitted instruction or any payload indices. -/
theorem decoded_command (h : ∀ i : Fin b.orderBits, b.order x i =
    (encodeOrder (s := s) put get move ops + branch.toNat).testBit i.val) :
    b.tag x false = branch ∧ b.command x =
      ⟨false,b.header (b.controlOf x) (b.utilityOf x),put,get,move,ops⟩ := by
  have h0 : b.Holds x 0 b.orderBits (encodeOrder (s := s) put get move ops + branch.toNat) := by
    refine ⟨by omega, fun i g => ?_⟩
    rw [Nat.zero_add,bitAt,dite_eq_left g]
    exact h ⟨i,g⟩
  rw [word_width, active_form] at h0
  have z : 2+branch.toNat < 2^2 := by cases branch <;> decide
  have mark := h0.lo z
  have tags : b.tag x false = branch ∧ b.tag x true = true := by
    have lo := mark.2 0 (by decide)
    have hi := mark.2 1 (by decide)
    rw [bitAt,dite_eq_left (by unfold orderBits;omega)] at lo hi
    exact ⟨lo.trans (by cases branch <;> rfl),hi.trans (by cases branch <;> rfl)⟩
  have h1 := h0.hi z
  have h2 := h1.hi (putPair_fits put)
  have p := pair_round (z := put) false (h1.lo (putPair_fits put))
  have q := pair_round (z := get) true (h2.lo (putPair_fits get))
  have h3 := h2.hi (putPair_fits get)
  rw [show 0+2+copyBits s+copyBits s = 2+2*copyBits s by omega] at h3
  have moves := fun i => putMove_fits (s := s) (move i)
  have fit := pack_fits _ moves
  have allMoves : b.peer x = move := by
    funext i
    exact move_round i ((h3.lo fit).field moves i)
  have allOps : b.gate x = ops := by
    funext i
    have a := (h3.hi fit).field (fun j => putGate_fits (ops j)) i
    exact (congrArg (opOf s) (a.value (putGate_fits _))).trans (opOf_put _)
  exact ⟨tags.1,by simp only [command,tags.2,↓reduceIte,p,q,allMoves,allOps]⟩

end Gacs.Paper.Uniform.Bus
