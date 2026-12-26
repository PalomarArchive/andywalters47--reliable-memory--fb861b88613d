module

public import Gacs.Paper.Uniform.LiveParityInvoke

/-! §19.1. Fixed duration of each multiplication. Operand
selection and register transfers are explicit old-source pulses.
No input-dependent number of instructions is used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev ListAt := ℕ → Inputs
def jobs (w : ℕ) (f : ListAt) : Job :=
  fun z => invoke w (f (z/cost w)) (z%cost w)

def cut (w t k : ℕ) := t+k*cost w

variable {x : Trace} {f : ListAt}

theorem cut_zero (w t : ℕ) : cut w t 0 = t := by simp [cut]
theorem cut_add (w t k j : ℕ) : cut w t (k+j) = cut w (cut w t k) j := by
  rw [cut,cut,cut,add_mul,Nat.add_assoc]
theorem cut_next (w t k : ℕ) : cut w t (k+1) = cut w t k+cost w := by
  rw [cut,cut,Nat.succ_mul,Nat.add_assoc]

def Keeps (k : ℕ) := (k < left ∨ sum < k) ∧ k < Slot.boxes

theorem cold {g : Inputs} (u : Keeps k) (e : g.dest ≠ k) (w z i : ℕ) :
    (invoke w g z i).action k = .keep := by
  have h := u.1
  unfold left sum at h
  unfold invoke
  split
  · exact other _ (by unfold left;omega)
  split
  · exact other _ (by unfold right;omega)
  split
  · unfold product
    split
    · exact other _ (by unfold acc;omega)
    exact untouched _ _ _ _ _ (by unfold sum acc;omega)
  exact other _ e.symm

abbrev Runs (w : ℕ) (x : Trace) (t n : ℕ) (f : ListAt) :=
  Plays w x t (n*cost w) (jobs w f)

theorem takeJob (p : Runs w x t n f) (e : k < n) :
    Plays w x (cut w t k) (cost w) (invoke w (f k)) := by
  apply p.block (u := k*cost w) (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ e)
  intro z h
  have a : 0 < cost w := by unfold cost;omega
  rw [jobs,Nat.mul_comm k,Nat.mul_add_div a,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem slice (p : Runs w x t n f) (e : u+v ≤ n) {g : ListAt}
    (h : ∀ k < v, f (u+k) = g k) :
    Runs w x (cut w t u) v g := by
  apply p.block (u := u*cost w) (by rw [← add_mul]; exact Nat.mul_le_mul_right _ e)
  intro z a
  have b : 0 < cost w := by unfold cost;omega
  have k := (Nat.div_lt_iff_lt_mul b).mpr a
  rw [jobs,jobs,Nat.mul_comm u,Nat.mul_add_div b,h _ k,Nat.mul_add_mod]

theorem unchanged (p : Runs (RS.width d) x t n f) (a : Keeps k)
    (off : ∀ i < n, (f i).dest ≠ k) :
    sheet d x (cut (RS.width d) t n) k = sheet d x t k := by
  funext j
  apply p.unchanged a.2 j.isLt
  intro z h
  have e : 0 < cost (RS.width d) := by unfold cost;omega
  exact cold a (off _ ((Nat.div_lt_iff_lt_mul e).mpr h)) _ _ _


end
end Gacs.Paper.Uniform.Live.Parity

