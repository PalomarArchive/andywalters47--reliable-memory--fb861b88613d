module

public import Gacs.Paper.Uniform.Fabric
public import Gacs.Paper.Frontier.Relay

/-! §§18.2–5 → 19.8–11. Orient a single in-colony Copy to
the right, reflecting addresses and slice order for a left
copy. A position is counted in *mail-width slices*. One of
the two tracks may be wider. The leading item is posted
first, then the earlier items in decreasing address order.
Use the widths specified by the prose on pp.175 and 177,
so that the sender ratio is the receiving length divided by
the sending length when the sender is wider. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Frontier
noncomputable section

/-- A local Copy within a protected interval of Q columns.
a,b are oriented starts, S,T the two slice multiplicities.
Unequal widths require disjoint intervals as on p.177. -/
structure Path (Q : ℕ) where
  a : ℕ
  b : ℕ
  S : ℕ
  T : ℕ
  n : ℕ
  ps : 0 < S
  pt : 0 < T
  narrow : S = 1 ∨ T = 1
  sender : S ∣ n
  receiver : T ∣ n
  left : a + n / S ≤ Q
  right : b + n / T ≤ Q
  forward : a + n / S ≤ b ∨ (S = T ∧ a ≤ b)

namespace Path
variable {Q : ℕ} (r : Path Q)

/-- d is the number of slices ahead of this one. -/
def index (d : ℕ) := r.n-1-d
def src (d : ℕ) := r.a + r.index d / r.S
def dst (d : ℕ) := r.b + r.index d / r.T

def origin (d : ℕ) := r.index d % r.S
def slot (d : ℕ) := r.index d % r.T

theorem position (d : ℕ) :
    (r.src d - r.a)*r.S + r.origin d = r.index d ∧
    (r.dst d - r.b)*r.T + r.slot d = r.index d := by
  simp only [src,dst,origin,slot,Nat.add_sub_cancel_left]
  exact ⟨Nat.div_add_mod' _ _,Nat.div_add_mod' _ _⟩

/-- Receive-mail uses (Fromaddr-a) modulo the receiver ratio.
If the sender is wider, there is only one receiver slice. -/
theorem receiving (d : ℕ) : (r.src d - r.a) % r.T = r.slot d := by
  rcases r.narrow with h|h <;> simp [src,slot,h,Nat.mod_one]

theorem distinct {d e : ℕ} (h : d < r.n) (k : e < r.n)
    (s : r.src d = r.src e) (u : r.dst d = r.dst e) : d = e := by
  rcases r.narrow with l|l
  · simp [src,l,index] at s
    omega
  simp [dst,l,index] at u
  omega

private theorem within {d a b : ℕ} (h : d < r.n) (p : 0 < a) (e : a ∣ r.n) :
    b + r.index d / a < b + r.n / a := by
  have t : r.index d < r.n := by unfold index; omega
  exact Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul p).mpr
    (t.trans_eq (Nat.div_mul_cancel e).symm)) _

theorem bounds {d : ℕ} (h : d < r.n) : r.src d ≤ r.dst d ∧ r.dst d < Q := by
  refine ⟨?_,(r.within h r.pt r.receiver).trans_le r.right⟩
  rcases r.forward with g|⟨g,k⟩
  · exact ((r.within h r.ps r.sender).le.trans g).trans (Nat.le_add_right _ _)
  unfold src dst
  rw [g]; omega

theorem length : r.n ≤ Q := by
  rcases r.narrow with h|h
  · have := r.left
    rw [h,Nat.div_one] at this; omega
  have := r.right
  rw [h,Nat.div_one] at this; omega

private theorem near {d a b : ℕ} (h : 0 < d) (k : d < r.n) (p : 0 < a) :
    b + r.index d / a ≤ b + r.index (d-1) / a ∧
    b + r.index (d-1) / a ≤ b + r.index d / a + 1 := by
  have i : r.index (d-1) = r.index d+1 := by unfold index; omega
  rw [i]
  refine ⟨Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_succ _)) _,?_⟩
  have t := Nat.div_le_div_right (show r.index d+1 ≤ r.index d+a by omega) (c := a)
  rw [Nat.add_div_right _ p] at t
  omega

/-- The legal adjacent addresses in 18.1 differ by zero or
one. This includes successive slices of a single wide cell. -/
theorem neighbor {d : ℕ} (h : 0 < d) (k : d < r.n) :
    (r.src d ≤ r.src (d-1) ∧ r.src (d-1) ≤ r.src d+1) ∧
    (r.dst d ≤ r.dst (d-1) ∧ r.dst (d-1) ≤ r.dst d+1) :=
  ⟨r.near h k r.ps,r.near h k r.pt⟩

end Path
end
end Gacs.Paper.Uniform.Fabric
