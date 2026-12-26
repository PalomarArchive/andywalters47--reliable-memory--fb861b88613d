module

public import Gacs.Paper.Wide.Fields

/-! The two scalar copy descriptors and one arbitrary peer row round-trip under physical decoding, including empty instructions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

open Twenty

variable {b : Bus s} {x : Word b.count} {a : ℕ}

theorem putPair_fits (z : Option (Piece s × Box s)) : putPair (s := s) z < 2^copyBits s := by
  cases z with
  | none => unfold putPair; positivity
  | some z =>
    rw [copyBits,Nat.add_assoc,pow_add,pow_add]
    exact digit_fits (by decide : 1 < 2) (digit_fits (piece_fits z.1) (box_fits z.2))

theorem putMove_fits (z : Option (Bool × Box s)) : putMove (s := s) z < 2^moveBits s := by
  cases z with
  | none => unfold putMove; positivity
  | some z =>
    rw [moveBits,pow_add]
    apply digit_fits _ (box_fits z.2)
    cases z.1 <;> decide

theorem read_none {t : ℕ} (h : b.Holds x t (copyBits s) 0) :
    b.bitAt x t = false := h.first (by unfold copyBits;omega)

theorem read_some {t : ℕ} {j : Piece s} {k : Box s}
    (h : b.Holds x t (copyBits s) (putPair (s := s) (some (j,k)))) :
    b.bitAt x t = true ∧ b.read x (t+1) (payloadBits s) = j.val ∧
    b.read x (t+1+payloadBits s) (mailboxBits s) = k.val := by
  rw [copyBits,Nat.add_assoc,putPair] at h
  have g := h.hi (by decide : 1 < 2^1)
  have e := (h.lo (by decide : 1 < 2^1)).first (by decide)
  exact ⟨e,(g.lo (piece_fits j)).value (piece_fits j),(g.hi (piece_fits j)).value (box_fits k)⟩

theorem pair_round {z : Option (Piece s × Box s)} (side : Bool)
    (h : b.Holds x (if side then 2+copyBits s else 2) (copyBits s) (putPair (s := s) z)) :
    b.pair x side = z := by
  cases z with
  | none =>
    have o := read_none h
    simp only [pair,o,Bool.false_eq_true,↓reduceIte]
  | some z =>
    have o := read_some (j := z.1) (k := z.2) h
    have p : z.1.val < s.next.P := z.1.isLt
    have k : z.2.val < mailCount s := z.2.isLt
    simp [pair,o.1,o.2.1,o.2.2,p,k]

theorem move_round {z : Option (Bool × Box s)} (i : Box s)
    (h : b.Holds x (2+2*copyBits s+i.val*moveBits s) (moveBits s) (putMove (s := s) z)) :
    b.peer x i = z := by
  cases z with
  | none =>
    have o := h.first (by unfold moveBits;omega)
    simp only [peer,o,putMove,Nat.zero_mod, Nat.zero_ne_one,decide_false,
      Bool.false_eq_true,↓reduceIte]
  | some z =>
    have d : 1+2*z.1.toNat < 2^2 := by cases z.1 <;> decide
    change b.Holds x (2+2*copyBits s+i.val*moveBits s) (2+mailboxBits s) (1+2*z.1.toNat+4*z.2.val) at h
    have o := (h.hi d).value (box_fits z.2)
    have low := h.lo d
    have e : b.bitAt x (2+2*copyBits s+i.val*moveBits s) = true := by
      rw [low.first (by decide)];cases z.1 <;> decide
    have t : b.bitAt x (2+2*copyBits s+i.val*moveBits s+1) = z.1 := by
      rw [low.2 1 (by decide)];cases z.1 <;> decide
    have k : z.2.val < mailCount s := z.2.isLt
    simp [peer,e,t,o,k]

end Gacs.Paper.Uniform.Bus
