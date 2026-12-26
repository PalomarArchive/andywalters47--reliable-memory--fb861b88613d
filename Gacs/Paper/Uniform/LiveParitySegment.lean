module

public import Gacs.Paper.Uniform.LiveParityFold

/-! §19.1. Translate a contribution program to its actual
column. At a left edge, no multiplication consumes the preceding
group's bit. The right edge is covered by the local width proof. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def localAt (a : Act) := ∀ (x : Plane) b y,
    actBit (source x (b+0)) y a = actBit (source (fun i => x (b+i)) 0) y a

def starts (o : Orders) := ∀ k, localAt (o.action k)

theorem starts_write (dst : ℕ) {a : Act} (h : localAt a) : starts (write dst a) := by
  intro k
  by_cases e : k=dst
  · rw [e,written];exact h
  rw [other _ e];intro _ _ _;rfl

theorem starts_flood (u v b z : ℕ) : starts (flood u v b z 0) := by
  apply starts_write
  unfold send
  split <;> [skip;split <;> [skip;rw [ite_eq_right (by omega)]]]
  all_goals intro _ _ _;rfl

theorem starts_product (w z : ℕ) : starts (product w z 0) := by
  unfold product
  split
  · apply starts_write;intro _ _ _;rfl
  unfold pair
  split
  · apply starts_flood 
  split
  · apply starts_flood
  split
  · apply starts_write;unfold mask;split <;> intro _ _ _ <;> rfl
  split <;> apply starts_write <;> intro _ _ _ <;> rfl

theorem starts_jobs (w n j i src z : ℕ) :
    starts (jobs w (weightOps w n j i src) z 0) := by
  have h : ∀ r, localAt ((weightOps w n j i src r).a 0) ∧
      localAt ((weightOps w n j i src r).b 0) := by
    intro r
    unfold weightOps coeffOps reciprocalOps raw
    split_ifs <;> constructor <;> intro _ _ _ <;> rfl
  unfold jobs invoke
  split
  · exact starts_write _ (h _).1
  split
  · exact starts_write _ (h _).2
  split
  · apply starts_product
  apply starts_write;intro _ _ _;rfl

def window (x : Trace) (b : ℕ) : Trace := fun t i => x t (b+i)

theorem weight_in {x : Trace} {N b src q : ℕ} {z : Check} {f : Job}
    (p : Plays N x t (charge (RS.width d)) f)
    (h : b+RS.width d ≤ N) (e : ∀ r, ∀ i < RS.width d, f r (b+i) =
      jobs (RS.width d) (weightOps (RS.width d) n z q src) r i) :
    Weight d (window x b) t n z q src := by
  intro r a i u k l
  have step := p r a (b+i) (by omega) k l
  rw [e r i u] at step
  cases i with
  | zero => rw [starts_jobs _ _ _ _ _ _ k] at step; exact step
  | succ i =>
    have eq : source (x (t+r)) (b+(i+1)) = source (window x b (t+r)) (i+1) := by
      funext o
      simp only [source,window,Nat.add_assoc,show b+(i+1)-1=b+i by omega,Nat.add_sub_cancel]
    rw [eq] at step
    exact step


end
end Gacs.Paper.Uniform.Live.Parity

