module

public import Gacs.Paper.Uniform.LiveParityPlan

/-! §19.1. The complement has one arithmetic stripe per
base bit and a parallel narrow stripe. Redundancy is stored
at the eight following physical locations. The work input
is staged separately from the old and new live fields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve
namespace Header

def prepared := 98
def position (W n i : ℕ) := if n*W ≤ i ∧ i < (n+8)*W then i/W-n else 8

def layout (N W n hi : ℕ) : Shape where
  N := N
  W := W
  P := 1
  n := n
  src := prepared
  dst := hi
  order := fun g _ => g
  input := id
  transport := fun i => i%W
  target := position W n

def atLevel (s : Level) (dst : ℕ) :=
  layout s.Q (54*s.P) (Height.checks s) (Live.high dst)

structure Bounds (N W n lo hi d : ℕ) : Prop where
  size : W = RS.width d
  fit : (n+8)*W ≤ N
  room : n+2*4+1 ≤ 2^RS.width d
  slots : (layout N W n hi).Slots lo

variable {N W lo hi j : ℕ}

theorem payable (s : Level) (ok : Height.Scale s.plan r) (h : j < 40) :
    Bounds s.Q (54*s.P) (Height.checks s) (Live.low j) (Live.high j)
      (Height.degree s r) := by
  refine ⟨(Height.width s ok).symm,Height.header s ok,Height.header_room s ok,?_⟩
  constructor
  all_goals simp only [layout,prepared,Live.high,Live.low,Slot.box,Bool.toNat_true,Bool.toNat_false,
    Shape.Safe,vacant,held,ready,Slot.boxes,left,result];omega

def address (W n z k : ℕ) := W*(n+z)+k

theorem inside {i k : ℕ} (b : i < n+8) (u : k < W) (fit : (n+8)*W ≤ N) :
    W*i+k < N := by
  have h := (Nat.mul_le_mul_right W b).trans fit
  rw [Nat.succ_mul,Nat.mul_comm i] at h
  omega

theorem directs (z : Check) (l : k < W) :
    position W n (address W n z k) = z.val ∧ (address W n z k)%W = k := by
  have h : 0 < W := by omega
  have x : n+z.val < n+8 := Nat.add_lt_add_left z.isLt _
  have v := inside x l le_rfl
  have y : n*W ≤ address W n z k := by
    rw [address,Nat.mul_add,Nat.mul_comm W n];omega
  rw [position,ite_eq_left ⟨y,v⟩,address,Nat.mul_add_div h,Nat.div_eq_of_lt l,
    Nat.add_zero,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

end Header


end
end Gacs.Paper.Uniform.Live.Parity

