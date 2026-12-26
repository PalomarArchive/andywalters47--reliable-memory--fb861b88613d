module

public import Gacs.Paper.Uniform.LiveParityShift

/-! §19.1. The accumulation scan samples every G-th column,
including the first, stopping after the requested group count.
No partial sum in the old work bank is carried into this pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def collect (G m : ℕ) : Choice := fun z _ =>
  if z = 0 then .take
  else if z < m*G ∧ z%G = 0 then .add
  else .ignore

variable {N src G m : ℕ} {x : Trace}

theorem skip_between (g : k*G < r) (l : r < (k+1)*G) (i m : ℕ) :
    collect G m r i = .ignore := by
  rw [Nat.succ_mul] at l
  have s : r%G = r-k*G := by
    conv => lhs;rw [show r=G*k+(r-k*G) by rw [Nat.mul_comm G];omega,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [collect,ite_eq_right (by omega),ite_eq_right (by omega)]

def strip (d : ℕ) (x : Trace) (t src b G k : ℕ) : Wire.Row d :=
  fun j => x t (b+j.val+k*G) src

def totals (f : ℕ → Wire.Row d) (m : ℕ) :=
  Wire.total fun k : Fin m => f k

theorem full_step (f : ℕ → Wire.Row d) (m : ℕ) :
    totals f (m+1) = Wire.plus (f m) (totals f m) := by
  apply Wire.injective d
  simp only [totals,Wire.value_plus,Wire.value_total]
  rw [Fin.sum_univ_castSucc,add_comm]
  rfl

theorem full_once (f : ℕ → Wire.Row d) : totals f 1 = f 0 := by
  apply Wire.injective d
  simp [totals,Wire.value_total]

variable (p : Sweeps N src true (collect G m) x t) {b : ℕ}
    (up : b+RS.width d ≤ G) (room : m*G ≤ N)

include p up room

theorem aggregate (j : Fin (RS.width d)) (e : k < m) :
    x (beat t ((k+1)*G)) (b+j.val) result = totals (strip d x t src b G) (k+1) j := by
  have iw : b+j.val < G := by omega
  have gp : 0 < G := by omega
  have step : ∀ r < m, x (beat t ((r+1)*G)) (b+j.val) result =
      (collect G m (r*G) (b+j.val)).use (x (beat t (r*G)) (b+j.val) result)
        (x t (b+j.val+r*G) src) := by
    intro r q
    have a : (r+1)*G ≤ N := (Nat.mul_le_mul_right G q).trans room
    have z := a
    rw [Nat.succ_mul] at z
    have h : b+j.val < N := by omega
    rw [idle p h (u:=r*G+1) (by rw [Nat.succ_mul];omega) a
      (fun _ s f => skip_between s f _ _),take_step p h (by omega),enters p (by omega)]
  induction k
  all_goals rw [step _ e]
  case zero =>
    rw [zero_mul,Nat.add_zero,collect,ite_eq_left rfl,Mode.use,full_once,strip,zero_mul,Nat.add_zero]
  case succ k ih =>
    rw [collect,ite_eq_right (by positivity),ite_eq_left ⟨(Nat.mul_lt_mul_of_pos_right e
      (by omega)),Nat.mul_mod_left _ _⟩,Mode.use,ih (by omega),full_step _ (k+1)]
    rfl


theorem collected (j : Fin (RS.width d)) (pos : 0 < m) :
    x (t+span N) (b+j.val) result = totals (strip d x t src b G) m j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have step := aggregate p up room j (show k < k+1 by omega)
  have h := room
  rw [Nat.succ_mul] at h
  apply Eq.trans _ step
  apply idle p (by omega) room le_rfl
  have e := j.isLt
  intro z a _
  rw [Nat.succ_mul] at a
  rw [collect,ite_eq_right (by omega),Nat.succ_mul,ite_eq_right (by omega)]

end
end Gacs.Paper.Uniform.Live.Parity

