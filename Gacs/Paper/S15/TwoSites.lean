module

public import Gacs.Paper.S15.Service

/-! P.157. Test an adjusted end consisting
of one revived member and the member it
came from. Project 14.22, 15.1 and the
faster 14.3 guard onto the same row. This
is not a trajectory of the whole machine. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (i : ℤ)

def spent := n-i.toNat*(2*p₂)
def endTick := iterateDie (fresh p₂) (spent n i)
def endLive := 0 ≤ i ∧ n < (i.toNat+1)*(2*p₂)
def endRow : Repair s :=
  let alive := tile a delta (i+10)
  let cell := if endLive n i then alive else kill alive
  let d := ((endTick n i).getD (fresh p₂)).dying
  ⟨⟨cell,fun j => if j then count healSpan else count 1,
      ⟨d,fun _ => false⟩,fun _ => .latent,fun _ => loaded p₀⟩,
    if i = 0 then 1 else 0,decide (i ≤ 1),fun _ => count 1⟩

def endView := atBody (endRow a n) i

/-- At nonnegative sites the exact
two-phase timer determines which of the
members remain. -/
theorem out_at (u : 0 ≤ i) : endTick n i = none ↔ ¬endLive n i := by
  rw [endTick,two_phases (by decide),endLive,spent,add_mul]
  norm_num [p₂,p₀,delta,healSpan]
  omega

/-- A surviving member has the original
letter, age and ordinary address. -/
theorem end_alive (h : endLive n i) :
    (endRow a n i).toCell = tile a delta (i+10) ∧
    (endRow a n i).kind = .member ∧ (endRow a n i).doomed = false := by
  simp only [endRow,ite_eq_left h]
  exact ⟨trivial,rfl,rfl⟩

/-- On a dead site neither adjacency
nor its old color suffices for a sibling. -/
theorem end_dead (h : ¬endLive n i) : (endRow a n i).kind = .latent := by
  simp only [endRow,ite_eq_right h]
  rfl

/-- Off the ends, all the sites needed
here have their actual address i+10. -/
theorem end_index (h : endLive n i) (b : i ≤ 1) (j : Bool) :
    ¬ endCell j (endRow a n i).toHead ∧ residueAt s (i+10) ≠ endAddr s j := by
  have q := (stages s).1
  have k := h.1
  have w : innerAddr s (i+10) := by unfold innerAddr; omega
  have v : residueAt s (i+10) = i+10 := Int.emod_eq_of_lt w.1 w.2
  have m : (endRow a n i).addr.val = i+10 := by
    rw [(end_alive a n i h).1,(tile_data _ _ _).1,v]
  rw [endCell,index,m,Int.emod_eq_of_lt w.1 w.2,v]
  cases j <;> simp [endAddr] <;> omega

/-- At either of the first two members
the physical sibling test reads precisely
whether the neighbor is still a member. -/
theorem end_pair (h : endLive n i) (b : i ≤ 1) (j : Bool) :
    paired (repairCells (endView a n i)) j ↔ endLive n (i+sign j) := by
  constructor
  · intro l
    have t : (endRow a n (i+sign j)).kind.live := l.2.2.1
    exact by_contradiction (fun e => t.2 (end_dead a n _ e))
  intro k
  refine ⟨rfl,?_⟩
  change siblings (endRow a n i).toCell (endRow a n (i+sign j)).toCell j
  rw [(end_alive _ _ _ h).1,(end_alive _ _ _ k).1,show i+sign j+10 = i+10+sign j by ring]
  exact (tile_pair a delta _ _ (end_index a n i h b j).2).2

end
end Gacs.Paper.Fifteen
