module

public import Gacs.Paper.Codec.Encode
public import Gacs.Paper.Uniform.LiveParityList

/-! §19.1. The same nine multiplication calls supply a
check coefficient at an information point or its normalizer
at the check point itself. The omitted factor is exactly one. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev Check := Fin (2*4)

def single (k : ℕ) := decide (k=0)
def digit (x k : ℕ) := (x+1).testBit k
def factor (n j x h k : ℕ) :=
  if h = j then single k else digit x k ^^ digit (n+h) k

def coeffOps (n j x dst : ℕ) : ListAt := fun r =>
  if r = 0 then ⟨constant (digit x),constant single,dst⟩
  else ⟨constant (factor n j x (r-1)),fromSlot dst,dst⟩

def termAt (d n : ℕ) (j : Check) (x : ℕ) (h : Check) : Wire.Row d :=
  if h = j then Wire.mark d 0
  else Wire.plus (Wire.point d x) (Wire.point d (n+h.val))

theorem factor_eq (n : ℕ) (j : Check) (u : ℕ) (h : Check) (k : Fin (RS.width d)) :
    factor n j u h k = termAt d n j u h k := by
  unfold factor termAt
  by_cases a : h = j
  · rw [ite_eq_left (congrArg Fin.val a),ite_eq_left a];rfl
  rw [ite_eq_right (fun e => a (Fin.ext e)),ite_eq_right a];rfl

theorem chain (S : ℕ → Wire.Row d) (v : Fin n → Wire.Row d)
    (h : ∀ i : Fin n, S (i.val+1) = Wire.mul (v i) (S i.val)) :
    Wire.value (S n) = Wire.value (S 0) * ∏ j, Wire.value (v j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have last := h (Fin.last n)
    rw [Fin.val_last] at last
    rw [last,Wire.value_mul,Fin.prod_univ_castSucc,ih (fun i => v i.castSucc)
      (fun i => h i.castSucc),mul_comm (Wire.value (v (Fin.last n))),mul_assoc]

variable {x : Trace} {u dst : ℕ} {z : Check}

theorem coefficient (p : Runs (RS.width d) x t 9 (coeffOps n z u dst))
    (lo : sum < dst) (hi : dst < Slot.boxes) :
    sheet d x (cut (RS.width d) t 9) dst = Wire.coeff n z (Wire.point d u) := by
  let S := fun i => sheet d x (cut (RS.width d) t (i+1)) dst
  have start : S 0 = Wire.mul (Wire.point d u) (Wire.mark d 0) := by
    have l := takeJob p (show 0 < 9 by decide)
    rw [coeffOps,ite_eq_left rfl] at l
    unfold S
    rw [cut_next]
    exact changed l hi (observed_constant (fun _ => rfl)) (observed_constant (fun _ => rfl))
  have step (i : Check) : S (i.val+1) = Wire.mul (termAt d n z u i) (S i.val) := by
    have l := takeJob p (show i.val+1 < 9 by omega)
    rw [coeffOps,ite_eq_right (by omega),Nat.add_sub_cancel] at l
    unfold S
    rw [cut_next _ _ (i.val+1)]
    exact changed l hi (observed_constant (factor_eq n z u i))
      (available_slot l (by unfold sum at lo;unfold left;omega) hi)
  have h := chain S (termAt d n z u) step
  rw [start,Wire.value_mul,Wire.one,mul_one] at h
  apply Wire.injective
  rw [Wire.coeff,Wire.value_mul,Wire.value_product]
  exact h


end
end Gacs.Paper.Uniform.Live.Parity

