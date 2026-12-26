module

public import Gacs.Paper.Uniform.LiveParityComplete
public import Gacs.Paper.Uniform.LiveStripeRead

/-! §19.3. Physical addresses for the low spread and two
adjacent high ribbons. The input slot can be at a nonzero
address, as in the central window of Update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Layout
open RS.Stripes (data half)
variable {P A H N z g : ℕ} {side : Bool}

/-- The old stack has P fields per physical address. -/
def dataAt (P A H : ℕ) (side : Bool) (g j k : ℕ) :=
  A + P*half H side (data P g j k) + k%P

def input (P W A H : ℕ) (side : Bool) (r : ℕ) :=
  let row := r/W
  dataAt P A H side (row/P) (row%P) (r%W)

theorem input_at (w a h g : ℕ) (s : Bool) (v : k < w) (b : j < P) :
    input P w a h s (j*w+k+g*(P*w)) = dataAt P a h s g j k := by
  have l : j*w+k+g*(P*w) = w*(P*g+j)+k := by ring
  have u : 0 < w := by omega
  have p : 0 < P := by omega
  simp only [input,l,Nat.mul_add_div u,Nat.mul_add_mod,Nat.mod_eq_of_lt v,
    Nat.div_eq_of_lt v,Nat.add_zero,Nat.mul_add_div p,Nat.div_eq_of_lt b,Nat.mod_eq_of_lt b]

theorem data_inside (b : 2 ≤ P) (l : j < P) (e : g < n+8)
    (long : 8*P ≤ n) (length : H = n*(54*P))
    (info : ¬(8*j ≤ g ∧ g < 8*j+8)) (u : k < 54*P)
    (room : A + P*(2*H) ≤ N) :
    dataAt P A H side g j k < N := by
  have h := Stripes.data_place l info u
  have fit : Stripes.first P (g+1) ≤ H := by
    rw [length,← Stripes.total P n long];exact Stripes.monotone b e
  have a := (Stripes.within h.1 h.2 fit side).1
  have p := Nat.mul_le_mul_left P a
  rw [Nat.mul_succ] at p
  have r := Nat.mod_lt k (show 0 < P by omega)
  unfold dataAt;omega

/-- Position on the high bank. The two redun bands are separated
by exactly 2H columns at the unloaded end. -/
def checkAt (P A H : ℕ) (side : Bool) (j z k : ℕ) :=
  A+(2*H)*(k%2)+half H (!side) (Stripes.check P (8*j+z) k)

def pitch (P : ℕ) := 54*(P-1)
def offset (A H : ℕ) (side : Bool) (i : ℕ) := half H (!side) ((i-A)%(2*H))
def label (P A H : ℕ) (side : Bool) (i : ℕ) := offset A H side i / pitch P
def bit (P A H : ℕ) (side : Bool) (i : ℕ) :=
  2*(offset A H side i % pitch P) + (i-A)/(2*H)

def target (P W A H : ℕ) (side : Bool) (i : ℕ) :=
  if A ≤ i ∧ i < A+4*H ∧ offset A H side i < H ∧
      label P A H side i < 8*P ∧ bit P A H side i < W
  then label P A H side i % 8 else 8

def transport (P W A H : ℕ) (side : Bool) (i : ℕ) :=
  label P A H side i / 8 * W + bit P A H side i

theorem placement (p : 2 ≤ P) (y : g < 8*P) (u : k < 54*P) :
    Stripes.check P g k = pitch P*g + k/2 ∧ k/2 < pitch P := by
  have h : Stripes.first P g = pitch P*g := by
    rw [Stripes.first,min_eq_left y.le,pitch,Nat.mul_comm g,
      ← Nat.sub_one_mul,Nat.mul_assoc]
  rw [Stripes.check,h]
  unfold pitch
  omega

end Layout


end
end Gacs.Paper.Uniform.Live.Parity

