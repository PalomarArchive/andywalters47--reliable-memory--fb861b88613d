module

public import Gacs.Paper.S15.Mother

/-! Extend the scan only in the case
singled out on p.150, while preserving the
pure D15.1 version in Trace and Cone. Build
the chain down to the requested date or an
age-zero germ start. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y z : ℤ} {a m n : ℕ} {ps : List Event}

structure LocalWrites : Prop extends LetterRules A where
  germs : germWrites A
  requests : wishWrites A

def rowStep (p q : Event) :=
  slowStep A p q ∧ q.t = p.t+1 ∧ (atCell A p).kind.live ∧
    (atCell A q).kind.live ∧ A.h p.x p.t ∉ A.M.L.bad ∧ A.h q.x q.t ∉ A.M.L.bad

def stretch (i : ℤ) (u : ℕ) (l : List Event) (j : ℤ) (v : ℕ) :=
  Chain (rowStep A) (tick i u) l (tick j v) ∧
    l.length+u = v ∧ |i-j| ≤ l.length ∧ intact A i u ∧ liveAt A i u

/-- At a site with the two clean rows
and previously issued wishes, the case of
a separate germ activation now supplies an
actual predecessor. -/
theorem back150 (g : Grid A) (r : LocalWrites A)
    (h : intact A x (n+1)) (l : liveAt A x (n+1))
    (b : soundRow A x n) (w : ∀ y, |y-x| ≤ 1 → authored A y n) :
    seed A (tick x (n+1)) ∨
      ∃ y, |y-x| ≤ 1 ∧ intact A y n ∧ liveAt A y n ∧
        rowStep A (tick y n) (tick x (n+1)) := by
  have d : ∀ y, intact A y n → liveAt A y n →
      slowStep A (tick y n) (tick x (n+1)) →
      rowStep A (tick y n) (tick x (n+1)) :=
    fun _ c i e => ⟨e,by simp [tick],i,l,c,h⟩
  rcases grid_back A g r.toLetterRules h l with e|(j|j)|⟨y,t,c,i,e⟩
  · exact Or.inl e
  · obtain ⟨m,f,y,t,z⟩ := j
    have e := Nat.succ.inj f
    subst m
    exact False.elim (z (b y t))
  · obtain ⟨y,t,c,i,e⟩ := grid_germ A g r.germs h b w j
    exact Or.inr ⟨y,t,c,i,d y c i (Or.inr e)⟩
  exact Or.inr ⟨y,t,c,i,d y c i (Or.inl e)⟩

/-- A cone is transitive on the integer
bottom grid. -/
theorem cone_trans {b : ℕ} (i : cone x n y m) (j : cone y m z b) :
    cone x n z b := by
  obtain ⟨f,g⟩ := i
  obtain ⟨h,k⟩ := j
  rw [abs_le] at g k
  exact ⟨h.trans f,by rw [abs_le]; omega⟩

/-- Adding a previously verified final
step to a directed trace keeps all dates
and endpoints, and counts exactly one link. -/
theorem extend_stretch (c : stretch A z m ps y n) (t : |y-x| ≤ 1)
    (f : rowStep A (tick y n) (tick x (n+1))) :
    stretch A z m (ps++[tick x (n+1)]) x (n+1) := by
  obtain ⟨p,d,b,k⟩ := c
  refine ⟨join p (.step f (.nil _)),?_,?_,k⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · rw [abs_le] at b t ⊢
    simp only [List.length_append,List.length_singleton]
    omega

/-- For the actual first grid and a table
satisfying the local assignments, a clean
cone with directed initial wishes supplies
a trace containing only slow moves. It stops
at the requested earlier row or a genuine
p.134 germ start. No ban on germ growth
is needed. -/
theorem directed_trace (g : Grid A) (r : LocalWrites A) (l : liveAt A x n) (e : a ≤ n)
    (clean : ∀ y t, a ≤ t → cone x n y t → intact A y t)
    (initial : ∀ y, cone x n y a → authored A y a) :
    ∃ m ≥ a, ∃ y ps, stretch A y m ps x n ∧ stops A a y m := by
  induction n generalizing x with
  | zero =>
    have h : intact A x 0 := clean _ _ e ⟨le_rfl,by simp⟩
    exact ⟨0,e,x,[],⟨.nil _,rfl,by simp,h,l⟩,Or.inl (by omega)⟩
  | succ n ih =>
    have k := clean x _ e (show cone x (n+1) x (n+1) from ⟨le_rfl,by simp⟩)
    have q : stretch A x (n+1) [] x (n+1) := ⟨.nil _,by simp,by simp,k,l⟩
    rcases lt_or_eq_of_le e with f|f
    · have h : a ≤ n := by omega
      have d : ∀ y, |y-x| ≤ 1 → cone x (n+1) y n :=
        fun _ t => cone_predecessor ⟨le_rfl,by simp⟩ t
      have v := authored_cone A g r.requests clean initial
      rcases back150 A g r k l (fun y t => clean y _ h (d _ t))
          (fun y t => v y _ h (d _ t)) with seed'|⟨y,t,_,p,u⟩
      · exact ⟨_,e,x,[],q,Or.inr seed'⟩
      obtain ⟨m,i,z,ps,c,b⟩ := ih p h
        (fun _ _ g' i' => clean _ _ g' (cone_trans (d y t) i'))
        (fun _ z' => initial _ (cone_trans (d y t) z'))
      exact ⟨m,i,z,_,extend_stretch A c t u,b⟩
    exact ⟨_,e,x,[],q,Or.inl f⟩

end
end Gacs.Paper.Fifteen
