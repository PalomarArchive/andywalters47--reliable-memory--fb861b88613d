module

public import Gacs.Paper.Uniform.LiveParityStay

/-! §19.1 → Packet. The actual old bits named by the placement
function determine every requested parity bit after the eight
ordered passes. In particular neither the input high ribbon nor
the previous contents of the work boxes are hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Shape
variable {a : Shape} {x : Trace} {z : Check}

theorem return_bit (p : a.Run x t) (h : i < a.N) (e : Safe a.dst) (k : a.target i = z.val)
    (ok : a.transport i < a.N) :
    x (t+a.length) i a.dst =
      x (a.moment t z.val+price a.N a.W) (a.transport i) result := by
  have q := step p (show z.val < 8 from z.isLt)
  obtain ⟨left,right⟩ := split_run q
  have copy := (split_run left).2
  obtain ⟨f,g⟩ := split_run right
  have l := g 0 (by decide) i h a.dst e.1.2
  rw [unload,ite_eq_left k,written] at l
  rw [stored p h e (show a.target i < z.val+1 by omega) z.isLt,Shape.next,
    checkCost,← Nat.add_assoc,sendCost,← Nat.add_assoc]
  refine Eq.trans l ?_
  change x (a.moment t z.val+a.valueCost+scans a.N) i result = _
  rw [normalized f h ok (by unfold External;decide),valueCost,← Nat.add_assoc,
    placed copy ok (by decide)]

def coord (a : Shape) (j g k : ℕ) := j*a.W + k + g*(a.P*a.W)

theorem complete {b : ℕ} (E : Stripes.Place a.n 4 b)
    (room : a.n+2*4+1 ≤ 2^RS.width d) (word : Block (Stripes.Row b d) a.n) (h : Fin b)
    (p : a.Run x t) (width_eq : a.W = RS.width d) (fit : (a.n+8)*(a.P*a.W) ≤ a.N)
    (free : External a.src) (safe : Safe a.dst)
    (l : j < a.P) (q : Fin (RS.width d))
    (order : ∀ g : Fin (a.n+2*4), a.order g j = ((E h).symm g).val)
    (old : ∀ y : Fin a.n, ∀ k : Fin (RS.width d),
      let col := a.input (a.coord j (E h (Fin.castAdd (2*4) y)).val k.val)
      col < a.N ∧ x t col a.src = Stripes.split word h y k)
    (at_i : i < a.N) (target : a.target i = z.val)
    (transport : a.transport i = j*a.W+q.val) :
    x (t+a.length) i a.dst =
      Stripes.lane E ((Stripes.code d E room).encode word) h (Fin.natAdd a.n z) q := by
  have w := (split_run (split_run (step p z.isLt)).1).1
  have op : Plays a.N x (a.moment t z.val) (price a.N (RS.width d))
      (reduce a.N (RS.width d) a.P a.n z held a.order) := by rw [← width_eq];exact w
  have ample : (a.n+8)*(a.P*RS.width d) ≤ a.N := by rwa [← width_eq]
  have ok : a.transport i < a.N := by
    have u := blocks_fit (show 0 < a.n+8 by omega) l _ fit
    rw [zero_mul] at u
    have e := q.isLt
    omega
  rw [return_bit p at_i safe target ok,transport,width_eq]
  refine produced E room word h op ample (by unfold Static;decide) l q order ?_
  intro y
  funext k
  let g := (E h (Fin.castAdd (2*4) y)).val
  have lim := blocks_fit (show g < a.n+8 from (E h (Fin.castAdd (2*4) y)).isLt) l _ fit
  have base : j*RS.width d+k.val+g*(a.P*RS.width d) = a.coord j g k.val := by
    rw [coord,width_eq]
  rw [strip,base]
  refine Eq.trans (stay p ?_ (old y k).1 free safe.2.1.symm z.isLt.le) (old y k).2
  have eq := k.isLt
  unfold coord
  omega

end Shape


end
end Gacs.Paper.Uniform.Live.Parity

