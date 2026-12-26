module

public import Gacs.Paper.Frontier.DuetVisitPrice

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}


/-- A later observation prices excluded starting dates, including
the four dwell warm-up. No change to the rule for admissible hits. -/
theorem visitFull (w : RimTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) (l : Time) (seen : belonging A o y b) :
    volume (leads l (misses A o y a b)) ≤
      ENNReal.ofReal (3200000000*(s.high:ℝ) + 89*l) := by
  let k : ℕ := 0
  have limit : k ≤ 32 := by unfold k;decide
  have mem : belonging A o ((ray s y j).place k) b := by
    simpa only [k,ray_zero] using seen
  let n := k+healSpan+1
  have small : n ≤ 76 := by unfold n; rw [show healSpan=43 by decide]; omega
  have span := w.visitPrice d law clk orders l small
  let X := beforeExtinction p (ray s y j) o a b n
  have sub : misses A o y a b ⊆ X ∪ Set.Ioc (a:ℝ) (beginRim s a:ℝ) := by
    intro z h
    rcases le_or_gt z (beginRim s a:ℝ) with early|late
    · exact .inr ⟨h.1.1,early⟩
    left
    have middle : z ∈ misses A o y (beginRim s a) b := ⟨⟨late,h.1.2⟩,h.2⟩
    refine ⟨by rwa [ray_zero],?_⟩
    intro all
    have age := missedTime middle
    have young := (geared s a).trans (age.2.1.trans_le age.2.2)
    obtain ⟨q,real⟩ := w.classify d clk orders (by omega) young le_rfl mem
    exact all q (Nat.lt_succ_of_le real.limited) k b age.2.2 le_rfl real

  have sub' : leads l (misses A o y a b) ⊆ leads l X ∪ Set.Ioc ((a:ℝ)-l) (beginRim s a:ℝ) := by
    rintro u ⟨z,m,lo,hi⟩
    rcases sub m with n|⟨left,right⟩
    · exact .inl ⟨z,n,lo,hi⟩
    exact .inr ⟨by linarith,lo.trans right⟩
  refine (measure_mono sub').trans ((measure_union_le _ _).trans
    ((add_le_add_left span _).trans ?_))
  rw [Real.volume_Ioc,beginRim,NNReal.coe_add]
  rw [show ((a:ℝ)+↑(4*s.high) - ((a:ℝ)-l)) = 4*(s.high:ℝ)+l by push_cast;ring]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have cost : familyPrice n + 4 ≤ 3200000000 := tariffRoom k limit
  have fee := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr cost)
    (NNReal.coe_nonneg s.high)
  rw [show (n:ℝ) = 44 by exact_mod_cast (show n=44 by unfold n k;decide)]
  push_cast at fee
  linarith only [fee]

end
end Gacs.Paper.Seventeen.Locus

