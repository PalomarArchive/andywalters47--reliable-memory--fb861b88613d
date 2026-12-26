module

public import Gacs.Paper.Uniform.LiveRibbonCheck

/-! §§19.7–11. Placement in the literal calendar. For Update
every candidate is encoded in the middle window, the vote
acts there, and the inverse spread reads exactly that same
window. For Refresh these are all at physical offset zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}

def voteAt (w : Visit) (u : Bool) := 60*w.s.Q + 3*w.runSlice u
def backAt (w : Visit) (u : Bool) := voteAt w u + w.s.Q
def shiftAt (w : Visit) (u : Bool) := backAt w u + 60*w.s.Q
def one (p : Plan) (s : Level) (u : Bool) (a : ℕ) : TableAt :=
  fun i => (visitAt p s i).onePacket u a

theorem portion (w : Visit) (u : Bool) : 0 < w.runSlice u := by
  rw [total];have := lengthCode w;omega

theorem charged (w : Visit) (u : Bool) :
    w.cycle u = shiftAt w u + (if u then 80*w.s.Q else 0) := rfl

theorem tail (w : Visit) (u : Bool) : shiftAt w u ≤ w.cycle u := by rw [charged];omega

theorem writtenAt (w : Visit) (u : Bool) (r t : ℕ) :
    w.slice u r (writeAt w u+t) =
      w.payload false (.bank (scratch u) (firstSlot w.s u))
        (.bank (Slot.check r) (firstSlot w.s u)) t := by
  cases u <;>
    simp only [writeAt,Visit.slice,scratch,firstSlot,Bool.false_eq_true,ite_false,ite_true,
      whole] <;> split_ifs <;> first | omega | (congr 1;omega)

theorem atPass (w : Visit) (u : Bool) (a r t : ℕ) (e : r < 3) (b : t < w.runSlice u) :
    w.onePacket u a (60*w.s.Q+r*w.runSlice u+t) = w.slice u r t := by
  have p := portion w u
  have l : (r+1)*w.runSlice u ≤ 3*w.runSlice u := Nat.mul_le_mul_right _ e
  rw [Nat.succ_mul] at l
  have div : (r*w.runSlice u+t)/w.runSlice u = r := by
    rw [Nat.mul_comm,Nat.mul_add_div p,Nat.div_eq_of_lt b,Nat.add_zero]
  have rem : (r*w.runSlice u+t)%w.runSlice u = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  simp only [Visit.onePacket,Nat.add_assoc,Nat.add_sub_cancel_left,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    ite_eq_left (show r*w.runSlice u+t < 3*w.runSlice u by omega),div,rem]

theorem atVote (w : Visit) (u : Bool) (a t : ℕ) (b : t < w.s.Q) :
    w.onePacket u a (voteAt w u+t) = tally (votedSlot u) (Slot.check 0) := by
  unfold voteAt Visit.onePacket votedSlot
  dsimp only
  split_ifs <;> first | omega | rfl

theorem atBack (w : Visit) (u : Bool) (a t : ℕ) (b : t < 60*w.s.Q) :
    w.onePacket u a (backAt w u+t) = Live.copy
      (spread w.s a (votedSlot u) (firstSlot w.s u) t true) := by
  unfold backAt voteAt Visit.onePacket
  dsimp only
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · rw [show 60*w.s.Q+3*w.runSlice u+w.s.Q+t-60*w.s.Q-3*w.runSlice u-w.s.Q = t by omega]
    rfl
  omega

theorem atShift (w : Visit) (a t : ℕ) :
    w.onePacket true a (shiftAt w true+t) = w.slide a t := by
  unfold shiftAt backAt voteAt Visit.onePacket
  dsimp only
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  rw [ite_eq_left rfl]
  congr 1
  omega

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
