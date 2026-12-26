module

public import Gacs.Paper.Uniform.LiveParityPlan

/-! §19.3 → Tracks.pack. Recover a payload symbol label from
a physical column, accounting for the width change after 8P
short groups. The formula is total natural arithmetic. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Address

def short (p : ℕ) := 54*(p-1)

def groupAt (p y : ℕ) :=
  if y < Stripes.first p (8*p) then y/short p
  else 8*p + (y-Stripes.first p (8*p))/(54*p)

variable {p g x H : ℕ}

theorem short_formula (e : g ≤ 8*p) : Stripes.first p g = g*short p := by
  rw [Stripes.first,min_eq_left e,Nat.mul_comm g,← Nat.sub_one_mul,short]
  ring

theorem tail_formula (e : 8*p ≤ g) (u : 2 ≤ p) :
    Stripes.first p g = Stripes.first p (8*p)+(g-8*p)*(54*p) := by
  have h : 8*p ≤ 8*p*p := Nat.le_mul_of_pos_right _ (by omega)
  have z : g*p = 8*p*p+(g-8*p)*p := by rw [← Nat.add_mul,Nat.add_sub_of_le e]
  rw [Stripes.first,Stripes.first,min_eq_right e,min_self,z,
    show 8*p*p+(g-8*p)*p-8*p = (8*p*p-8*p)+(g-8*p)*p by omega]
  ring

theorem bracket (u : 2 ≤ p) (x : ℕ) :
    Stripes.first p (groupAt p x) ≤ x ∧ x < Stripes.first p (groupAt p x+1) := by
  unfold groupAt
  split
  next h =>
    have a : 0 < short p := by unfold short;omega
    rw [short_formula le_rfl] at h
    have g := (Nat.div_lt_iff_lt_mul a).mpr h
    rw [short_formula g.le,short_formula g]
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul a).mp (Nat.lt_succ_self _)⟩
  next h =>
    have a : 0 < 54*p := by omega
    let b := (x-Stripes.first p (8*p))/(54*p)
    have f : 8*p ≤ 8*p+b := Nat.le_add_right ..
    rw [tail_formula f u,tail_formula (Nat.le_succ_of_le f) u,
      Nat.add_sub_cancel_left,show 8*p+b+1-8*p=b+1 by omega]
    unfold b
    have b := Nat.div_mul_le_self (x-Stripes.first p (8*p)) (54*p)
    have c := (Nat.div_lt_iff_lt_mul a).mp (Nat.lt_succ_self ((x-Stripes.first p (8*p))/(54*p)))
    rw [Nat.succ_eq_add_one] at c
    omega

theorem located (u : 2 ≤ p) (x : ℕ) :
    x - Stripes.first p (groupAt p x) < Stripes.pitch p (groupAt p x) := by
  obtain ⟨a,b⟩ := bracket u x
  rw [Stripes.step (by omega : 0 < p)] at b
  omega

theorem index (u : 2 ≤ p) (enough : 8*p ≤ n) (l : H = n*(54*p)) (h : x < H) :
    groupAt p x < n+8 := by
  by_contra! e
  have a := Stripes.monotone u e
  rw [Stripes.total p n enough] at a
  have b := (bracket u x).1
  omega

end Address


end
end Gacs.Paper.Uniform.Live.Parity

