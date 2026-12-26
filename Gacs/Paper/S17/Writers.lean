module

public import Gacs.Paper.S17.PairRule

/-! Lemma 17.2 and the protected §20.2 runs. Link the local
age writers to Glue, allowing delays between the tested row and
the written row. The two sites may use different dates. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y : ℕ → Marked s} {j : Bool}
    {a b : ℕ → ℤ} {n L t u : ℕ}

def levels (x : ℕ → Marked s) (a : ℕ → ℤ) (i : ℕ) :=
  height (x i).toCell (a i)

def negative (x : ℕ → Marked s) (i : ℕ) := down (x i)

def hadMark (x : ℕ → Marked s) (i : ℕ) := (x i).frozen.val ≠ 0

inductive Order (x y : ℕ → Marked s) (a : ℕ → ℤ) (j : Bool) (u t L : ℕ) : Prop
  | sync (m : Bool → Depth) (r : Input (Marked s))
      (site : r.center = x u) (peer : r.side j = y u) (call : moves r m)
      (age : a (t+1) = a u + sign (x u).raise)
  | advance (r : Input (Cell s)) (c : Counter p₁)
      (site : r.center = (x u).toCell) (peer : r.side j = (y u).toCell)
      (adj : r.adjacent j) (call : (march r c).1 ≠ r.center)
      (age : a (t+1) = a u + 1) (free : recentlyFree (hadMark x) u L)
  | finish (last : (x u).age.val = s.U-1) (next : (x (t+1)).age.val = 0)
      (same : (x (t+1)).color = (x u).color) (age : a (t+1) = a u + 1)
      (test : siblings (x u).toCell (y u).toCell j → siblings (x (t+1)).toCell (y u).toCell j)
      (free : recentlyFree (hadMark x) u L)

structure Heard (x y : ℕ → Marked s) (a b : ℕ → ℤ) (j : Bool) (L n : ℕ) : Prop where
  neighbors : ∀ i, i ≤ n → Matched (x i).toCell (y i).toCell j
  lifted : ∀ i, i ≤ n → represents (x i).toCell (a i) ∧ represents (y i).toCell (b i)
  writes : ∀ t, t < n → levels x a (t+1) ≠ levels x a t → ∃ u,
    u ≤ t ∧ t ≤ u+L ∧ (∀ r, u ≤ r → r ≤ t → x r = x u ∧ a r = a u) ∧
    (x (t+1)).addr = (x u).addr ∧ Order x y a j u t L

/-- Every age-changing checked call, with the stated readiness
condition for forward writes, pays the opposite-sign guard in
the overlapping-read proof. -/
theorem one_order
    (neighbors : ∀ i, i ≤ n → Matched (x i).toCell (y i).toCell j)
    (lifted : ∀ i, i ≤ n → represents (x i).toCell (a i) ∧ represents (y i).toCell (b i)) (d : t < n)
    (r : u ≤ t) (l : t ≤ u+L) (f : ∀ i, u ≤ i → i ≤ t → x i = x u ∧ a i = a u)
    (g : (x (t+1)).addr = (x u).addr) (h : Order x y a j u t L)
    (q : linked (levels x a u) (levels y b u)) :
    linked (levels x a (t+1)) (levels y b u) ∧
    Permission (negative x) (negative y) u t L (motion (levels x a) t) ∧
    (0 < motion (levels x a) t → ¬negative y u ∨ recentlyFree (hadMark x) u L) := by
  have exact₀ : ∀ i, u ≤ i → i ≤ t → levels x a i = levels x a u := by
    intro i z m
    obtain ⟨y₀,w⟩ := f i z m
    rw [levels,y₀,w]
    rfl
  have z₀ := exact₀ t r le_rfl
  have own : ∀ i, u ≤ i → i ≤ t → (negative x i ↔ negative x u) := by
    intro i z m
    unfold negative
    rw [(f i z m).1]
  have same : levels x a (t+1) = height (x u).toCell (a (t+1)) := by
    simp only [levels,height,centerDist,g]
  have i := r.trans_lt d
  have o := neighbors u i.le
  obtain ⟨j₀,k₀⟩ := lifted u i.le
  have forward : a (t+1) = a u+1 → recentlyFree (hadMark x) u L →
      Permission (negative x) (negative y) u t L (motion (levels x a) t) ∧
      (0 < motion (levels x a) t → ¬negative y u ∨ recentlyFree (hadMark x) u L) := by
    intro m w
    have e : recentlyFree (negative x) u L := fun i k h a => w i k h a.1
    refine ⟨⟨r,own,l,fun _ => ⟨e _ le_rfl le_self_add,Or.inr e⟩,?_⟩,fun _ => Or.inr w⟩
    rw [motion,same,z₀,m,levels]
    unfold height
    omega
  cases h with
  | sync m z site peer call age =>
    have w := single_sync z m site peer o j₀ k₀ q call
    refine ⟨by rw [same,age]; exact w.1,⟨r,own,l,?_,?_⟩,?_⟩
    · rw [motion,same,z₀,age,levels]
      unfold height
      intro h
      have s : (x u).raise = true := by
        cases e : (x u).raise <;> simp [sign,e] at h ⊢
      exact ⟨(w.2.1 s).1,Or.inl (w.2.1 s).2⟩
    · rw [motion,same,z₀,age,levels]
      unfold height
      intro h
      have s : (x u).raise = false := by
        cases e : (x u).raise <;> simp [sign,e] at h ⊢
      exact w.2.2 s
    rw [motion,same,z₀,age,levels]
    unfold height
    intro h
    have s : (x u).raise = true := by
      cases e : (x u).raise <;> simp [sign,e] at h ⊢
    exact Or.inl (w.2.1 s).2
  | advance z c site peer adj call age free =>
    refine ⟨?_,forward age free⟩
    rw [same,age]
    exact single_march z c site peer adj o j₀ k₀ q call
  | finish last next c age guard free =>
    refine ⟨?_,forward age free⟩
    have y₀ := (lifted (t+1) d).1
    rw [age] at y₀
    rw [same,age]
    exact single_forward o j₀ k₀ q g (neighbors (t+1) d).this.1 c y₀ guard

/-- Specialize the one-call argument to a retained writer log. -/
theorem check_order (p : Heard x y a b j L n) (d : t < n)
    (r : u ≤ t) (l : t ≤ u+L) (f : ∀ i, u ≤ i → i ≤ t → x i = x u ∧ a i = a u)
    (g : (x (t+1)).addr = (x u).addr) (h : Order x y a j u t L)
    (q : linked (levels x a u) (levels y b u)) :
    linked (levels x a (t+1)) (levels y b u) ∧
    Permission (negative x) (negative y) u t L (motion (levels x a) t) ∧
    (0 < motion (levels x a) t → ¬negative y u ∨ recentlyFree (hadMark x) u L) :=
  one_order p.neighbors p.lifted d r l f g h q

/-- An occupied pair with checked writers therefore has the
permission logs for overlapping dates. -/
theorem admits (p : Heard x y a b j L n) :
    permits (levels x a) (levels y b) (negative x) (negative y) L n := by
  intro t d e
  obtain ⟨u,r,l,f,g,h⟩ := p.writes t d e
  refine ⟨u,r,?_,fun q => ⟨(check_order p d r l f g h q).1,(check_order p d r l f g h q).2.1⟩⟩
  intro i z m
  rw [levels,levels,(f i z m).1,(f t r le_rfl).1,(f i z m).2,(f t r le_rfl).2]

/-- Starting from any legal lifted member edge, the two actual
writers keep the physical sibling link through the whole interval,
including simultaneous and staggered corrections. -/
theorem preserved (p : Heard x y a b j L n) (q : Heard y x b a (!j) L n)
    (h : linked (levels x a 0) (levels y b 0)) (m : t ≤ n) :
    siblings (x t).toCell (y t).toCell j :=
  adjacent (p.neighbors t m) (p.lifted t m).1 (p.lifted t m).2
    (continued h (admits p) (admits q) t m)

end
end Gacs.Paper.Seventeen
