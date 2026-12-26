module

public import Gacs.Paper.S15.Changes

/-! Lemma 15.8 and Corollary 15.13.
The variation argument on the actual
assembled bottom traces checks live updates
and uses current sibling links. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {x : ℤ} {a n : ℕ}

def letter (p : Event) := A.h p.x p.t

def liveChange (w z : S) :=
  Ten.allowed A.M.L A.M.Tr w z ∧ (A.F w).kind.live ∧ (A.F z).kind.live

def ageTable :=
  ∀ w z, liveChange A w z → writesAge (A.F w).toCell (A.F z).toCell

/-- At a long vertical step on the
assembled bottom path, the two letters
are a legal live-to-live update, even
beside a damaged neighbor. -/
theorem actual_age (g : Grid A) (v : cleanStep A) (h : rowStep A p q)
    (k : tall A p q) : liveChange A (letter A p) (letter A q) := by
  refine ⟨?_,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨i,c⟩ := switches_integer g.held k.2.1
  have e : q.t = ↑(i+1) := by rw [h.2.1,c,Nat.cast_succ]
  have d := k.1.1
  obtain ⟨l,r⟩ := h.2.2.2.2
  unfold letter
  rw [c] at l ⊢
  rw [← d,e] at r ⊢
  exact v _ _ l r

/-- Every vertical step uses a real
writer. Every parental step has zero
cost even if it changes sites. -/
theorem row_age (g : Grid A) (v : cleanStep A) (r : ageTable A)
    (h : rowStep A p q) : |ageStep A p q| ≤ 1 := by
  rcases h.1 with (k|k)|k
  · exact writer_amount (r _ _ (actual_age A g v h k))
  · rw [age_copy A (Or.inl k)]; decide
  rw [age_copy A (Or.inr k)]; decide

/-- The resulting path retains the
time and exceptional counts and the
age variation proof on every link. -/
theorem skirt_variation (g : Grid A) (v : cleanStep A) (r : ageTable A)
    (h : skirts A x a n) :
    ∃ m ≥ a, ∃ i ps, stops A a i m ∧ TraceBudget A (tick i m) ps (tick x n) ∧
      Chain (fun p q => |ageStep A p q| ≤ 1) (tick i m) ps (tick x n) := by
  obtain ⟨m,l,b,i,y,z,ls,hs,us,t,c,w,f,d⟩ := h
  have u := weaken c.1 (fun _ _ e => row_link A e)
  have e := weaken d.1 (fun _ _ e => row_link A e)
  have j : Chain (link150 A) (tick y b) hs (tick z b) :=
    weaken w (fun _ _ k => Or.inl (Or.inr (Or.inl k.1)))
  refine ⟨m,l,i,_,t,⟨join u (join j e),?_⟩,?_⟩
  · rw [joined_missed A c.1,joined_missed A w,
      missed_slow A (weaken c.1 (fun _ _ a => a.1)),
      missed_slow A (weaken d.1 (fun _ _ a => a.1))]
    have p := missed_size A (tick y b) hs
    omega
  refine join (weaken c.1 (fun _ _ k => row_age A g v r k))
    (join (weaken w ?_) (weaken d.1 (fun _ _ k => row_age A g v r k)))
  rintro _ _ ⟨_,_,_,k,_⟩
  exact sibling_offset k

end
end Gacs.Paper.Fifteen
