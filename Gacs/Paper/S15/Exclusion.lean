module

public import Gacs.Paper.S15.Entry

/-! The two age exclusions actually
requested at p.154, expressed on a path
with the chosen links and an explicit
check for the unresolved reverse cut. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p i q : Event} {ps : List Event} {k L : ℕ} {x : Time}

def forwardOnly (p q : Event) := routeStep A p q ∧ ¬underflow A p q

/-- With no outward reversed cut or
negative synchronization across zero,
the exception found above is impossible. -/
theorem forward_safe (h : Chain (forwardOnly A) p ps q) : ¬firstCut A p ps q := by
  rintro ⟨i,j,ls,us,e,a,u,b,_⟩
  subst ps
  induction a with
  | nil =>
    cases h with
    | step c _ => exact c.2 b
  | step _ _ ih =>
    cases h with
    | step _ l => exact ih u b l

/-- Neither an age-zero germ at the
start nor an original vertex with the
germ age of part 4 can occur on such a
path. The other premises of the geometric
gap argument are not being inferred. -/
theorem excludes (g : Grid A) (v : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (forwardOnly A) p ps q) (b : TraceBudget A p ps q)
    (d : 2*k+9*L*p₂ < 2*s.U) (a : 0 < L) (w : q.t ≤ x+L*tau p₂ A.M.P.upper)
    (z : x ≤ p.t) (o : oldEnd A k L q) :
    ¬seed A p ∧ ∀ i, vertex p ps i → (atCell A i).kind = .germ → ¬rightAgeAt A x k i := by
  have e : Chain (routeStep A) p ps q := weaken h (fun _ _ c => c.1)
  constructor
  · intro c
    have m : 2*A.M.P.upper ≤ 3*A.M.P.lower := by rw [g.period]; norm_num [Ten.one]
    have l := count_strict A b (weaken h (fun _ _ _ => grid_charge A g _ _))
      m (w.trans (add_le_add_left z _)) a
    exact forward_safe A h (seed_case A g v r f e d o l c)
  intro i u l t
  obtain ⟨ls,us,rfl,c,m⟩ := at_vertex h u
  have n := weaken m (F := routeStep A) (fun _ _ c => c.1)
  have g' := keep_budget A b (weaken c (fun _ _ y => y.1)) n
  exact forward_safe A m (entry_case A g v r f n g' d a w o l t)

end
end Gacs.Paper.Fifteen
