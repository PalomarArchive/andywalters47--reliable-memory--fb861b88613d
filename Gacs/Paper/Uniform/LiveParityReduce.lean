module

public import Gacs.Paper.Uniform.LiveParityGroup

/-! §19.1 → Packet. Conditional only on the job's gate trace,
capacity and the normalized input, the resulting 95 bank contains
one check group of the actual code. There is no hypothesis about
an output bit or a codeword test. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def price (N W : ℕ) := charge W + span N

def reduce (N W P n z src : ℕ) (e : Permute) : Job := fun r i =>
  if r < charge W then group W P n z src e r i
  else sweep N contribution true (collect (P*W) (n+8)) (r-charge W) i

theorem pulses {N P src : ℕ} {x : Trace} {z : Check} {e : Permute}
    (p : Plays N x t (price N (RS.width d)) (reduce N (RS.width d) P n z src e))
    (room : (n+8)*(P*RS.width d) ≤ N) (free : Static src)
    (l : j < P) (q : Fin (RS.width d)) :
    x (t+price N (RS.width d)) (j*RS.width d+q.val) result =
      (Wire.total fun g : Fin (n+2*4) =>
        portion n z (e g j) (strip d x t src (j*RS.width d) (P*RS.width d) g)) q := by
  let W := RS.width d
  have a : Plays N x t (charge W) (group W P n z src e) := by
    have h := p.block (u:=0) (v:=charge W) (g:=group W P n z src e)
      (by unfold price W; omega) (by
        intro r h;funext i;rw [zero_add,reduce,ite_eq_left h])
    rwa [Nat.add_zero] at h
  have b : Sweeps N contribution true (collect (P*W) (n+8)) x (t+charge W) := by
    apply p.block (u:=charge W) (by unfold price;exact le_rfl)
    intro r _
    funext i
    rw [reduce,ite_eq_right (by unfold W;omega),Nat.add_sub_cancel_left]
  have up : j*W+W ≤ P*W := by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ l
  have h := collected b up room q (by omega)
  rw [price,← Nat.add_assoc,h]
  apply congrFun
  apply congrArg Wire.total
  funext g
  exact strip_value a l g.isLt room free

theorem produced {N P src b : ℕ} {x : Trace} {e : Permute} {z : Check}
    (E : Stripes.Place n 4 b) (room : n+2*4+1 ≤ 2^RS.width d)
    (word : Block (Stripes.Row b d) n) (h : Fin b)
    (p : Plays N x t (price N (RS.width d)) (reduce N (RS.width d) P n z src e))
    (fit : (n+8)*(P*RS.width d) ≤ N) (free : Static src)
    (l : j < P) (q : Fin (RS.width d))
    (order : ∀ g : Fin (n+2*4), e g j = ((E h).symm g).val)
    (old : ∀ i : Fin n, strip d x t src (j*RS.width d) (P*RS.width d)
      (E h (Fin.castAdd (2*4) i)).val = Stripes.split word h i) :
    x (t+price N (RS.width d)) (j*RS.width d+q.val) result =
      Stripes.lane E ((Stripes.code d E room).encode word) h (Fin.natAdd n z) q := by
  rw [pulses p fit free l q,← packet E room word h z
    (fun g => strip d x t src (j*RS.width d) (P*RS.width d) g) old]
  simp only [order]


end
end Gacs.Paper.Uniform.Live.Parity

