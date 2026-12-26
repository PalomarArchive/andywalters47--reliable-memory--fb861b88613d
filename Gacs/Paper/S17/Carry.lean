module

public import Gacs.Paper.S17.Overlap

/-! Lemma 17.2(4) into §20.2. Derive the gate at the first
contact from the actual marked orders. In particular an update
observed before contact but committed after it can only be the
single still needed move in the sign seen at the fracture. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : ℕ → Marked s} {a b : ℕ → ℤ} {j : Bool}
    {n L k t u : ℕ}

def oriented (x y : ℕ → Marked s) (a b : ℕ → ℤ) (k : ℕ) :=
  hadMark x k ∧ ((x k).raise = true ∧ levels x a k + 3 ≤ levels y b k ∨
    (x k).raise = false ∧ levels y b k + 3 ≤ levels x a k)

/-- Any of the three active age writers takes at most one
age step in a switch, regardless of the pair's prior status. -/
theorem displacement (p : Heard x y a b j L n) (m : k < n) :
    -2 ≤ motion (levels x a) k ∧ motion (levels x a) k ≤ 2 := by
  by_cases e : levels x a (k+1) = levels x a k
  · simp [motion,e]
  obtain ⟨u,r,_,f,g,h⟩ := p.writes k m e
  have v := f k r le_rfl
  simp only [motion,levels,height,centerDist,v.1,v.2,g]
  cases h with
  | sync _ _ _ _ _ e =>
    cases y : (x u).raise <;> simp [sign,y] at e <;> omega
  | advance _ _ _ _ _ _ e _ => omega
  | finish _ _ _ e _ _ => omega

/-- A held mark from the pre-contact side can only spend its
own sign. Neither kind of forward timer is free. -/
theorem leftover (h : Order x y a j u t L) (m : hadMark x k)
    (r : u ≤ k) (l : k < t) (z : t ≤ u+L)
    (f : ∀ i, u ≤ i → i ≤ t → x i = x u ∧ a i = a u) (g : (x (t+1)).addr = (x u).addr) :
    Residual (levels x a) (negative x) k t L ∧
      motion (levels x a) t = 2*sign (x k).raise := by
  have fixed : ∀ i, u ≤ i → i ≤ t → levels x a i = levels x a u := by
    intro i d e
    rw [levels,(f i d e).1,(f i d e).2]; rfl
  have free : ¬recentlyFree (hadMark x) u L := by
    intro y₀
    have b := y₀ _ le_rfl le_self_add
    rw [hadMark,← (f k r l.le).1] at b
    exact b m
  have move : motion (levels x a) t = 2*sign (x k).raise := by
    cases h with
    | sync _ _ _ _ _ e =>
      rw [motion,fixed t (by omega) le_rfl]
      simp only [levels,height,centerDist,(f k r l.le).1,e,g]
      omega
    | advance _ _ _ _ _ _ _ h => exact (free h).elim
    | finish _ _ _ _ _ h => exact (free h).elim
  have constant : ∀ i, k ≤ i → i ≤ t → x i = x k :=
    fun i q l₀ => (f i (r.trans q) l₀).1.trans (f k r l.le).1.symm
  refine ⟨⟨(fixed _ (by omega) l).trans (fixed _ r l.le).symm,by omega,?_,?_⟩,move⟩
  · intro a₀ i b₀ e
    rw [negative,constant i b₀ e]
    cases y₀ : (x k).raise <;> simp [sign,y₀,down] at move ⊢; omega
  intro a₀ i b₀ e
  rw [negative,constant i b₀ e]
  refine ⟨m,?_⟩
  cases y₀ : (x k).raise <;> simp [sign,y₀] at move ⊢; omega

/-- Each leftover still preserves the link when tested against
the newly joined row, even when it was originally waiting while
the two sides differed by three. -/
theorem join_order (p : Heard x y a b j L n) (q : Heard y x b a (!j) L n)
    (m : k < n) (o : oriented x y a b k)
    (l : linked (levels x a (k+1)) (levels y b (k+1))) :
    Gate (levels x a) (levels y b) (negative x) (negative y) (hadMark x) k n L := by
  refine ⟨o.1,by unfold linked; have z := o.2; omega,l,?_⟩
  intro t a₀ c e
  obtain ⟨u,r,z,f,g,h⟩ := p.writes t c e
  have v : ∀ i, u ≤ i → i ≤ t → levels x a i = levels x a t := by
    intro i b d
    rw [levels,levels,(f i b d).1,(f t r le_rfl).1,(f i b d).2,(f t r le_rfl).2]
  refine ⟨u,r,v,?_⟩
  rcases lt_or_ge k u with k₀|k₀
  · rw [max_eq_right k₀]
    intro b₀
    obtain ⟨y₀,d⟩ := check_order p c r z f g h b₀
    exact ⟨y₀,Or.inr ⟨k₀,d⟩⟩
  rw [max_eq_left (by omega : u ≤ k+1)]
  intro _
  obtain ⟨w,d⟩ := leftover h o.1 k₀ a₀ z f g
  refine ⟨?_,Or.inl ⟨k₀,w⟩⟩
  have c₀ := v k k₀ a₀.le
  have u₀ := w.fixed
  have z₀ := displacement q m
  unfold motion at d z₀
  unfold linked at l ⊢
  rcases o.2 with ⟨m₀,y₀⟩|⟨m₀,y₀⟩ <;> simp [m₀,sign] at d <;> omega

end
end Gacs.Paper.Seventeen
