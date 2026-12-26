module

public import Gacs.Paper.Uniform.Progress

/-! §§8.11, 19.5 → §20.2. A legal call may observe both neighbours
strictly before the write time. If the centre stayed still, a successful
move computed then is still the same permitted move at commit. The two
neighbours can change simultaneously and repeatedly. Disabled calls
may stay idle. No service assumption enters this conclusion. -/

@[expose] public section

namespace Gacs.Paper.Uniform.PendingRead
open Eight Nine
open scoped Classical
noncomputable section
variable {M : Computer} {s : ℕ} {x y : ℤ} {a b t : ℕ}
    {η : Rows ℤ (Full M.work)}

def now (M : Computer) (η : Rows ℤ (Full M.work)) (t : ℕ) (x : ℤ) :=
  η (t+1) x = η t x ∨ η (t+1) x = nextRow (marching M) (η t) x

def sampled (M : Computer) (η : Rows ℤ (Full M.work)) (t : ℕ) (x : ℤ) (a : ℕ) :=
  a ≤ t ∧ (∀ i, a ≤ i → i ≤ t → η i x = η a x) ∧
    η (t+1) x = nextRow (marching M) (η a) x

theorem side (ready : x ∈ free (marching M) (η t))
    (link : linked x y) (advance : now M η t y) :
    waitsFor (η t x) (η (t+1) y) ∧
    sees (η t x) (η (t+1) y) = sees (η t x) (η t y) := by
  by_cases still : η (t+1) y = η t y
  · rw [still]
    exact ⟨waiting ready link,rfl⟩
  have write := advance.resolve_left still
  have freeY : y ∈ free (marching M) (η t) := ne_of_eq_of_ne write.symm still
  have h := preserved_view freeY ready link
  rw [chosen] at h
  rw [write]
  exact h

theorem same (ready : x ∈ free (marching M) (η t))
    (held : η (t+1) x = η t x) (near : ∀ y, linked x y → now M η t y) :
    nextRow (marching M) (η (t+1)) x = nextRow (marching M) (η t) x := by
  have run := (may_iff M _ _).mp ready
  obtain ⟨l,d⟩ := side ready (.inl rfl) (near (x-1) (.inl rfl))
  obtain ⟨r,e⟩ := side ready (.inr rfl) (near (x+1) (.inr rfl))
  have run' : may (η (t+1) (x-1)) (η t x) (η (t+1) (x+1)) := ⟨run.1,l,r⟩
  simp only [nextRow,triple,marching,held,ite_eq_left run']
  refine Eq.trans ?_ (ite_eq_left run).symm
  unfold action
  rw [d,e]

theorem pending (q : Uniform.inner s x) (r : a ≤ t)
    (old : ∀ i, a ≤ i → i ≤ t → η i x = η a x)
    (prior : ∀ i < t, ∀ y, Uniform.closed s y → now M η i y)
    (ready : x ∈ free (marching M) (η a)) :
    nextRow (marching M) (η t) x = nextRow (marching M) (η a) x := by
  induction t,r using Nat.le_induction with
  | base => rfl
  | succ i l ih =>
    have eq := ih (fun k b u => old k b (by omega)) (fun k b => prior k (by omega))
    have still := old i l (by omega)
    have ok : x ∈ free (marching M) (η i) := by
      change nextRow _ _ _ ≠ _
      rw [eq,still]
      exact ready
    exact (same ok ((old _ (by omega) le_rfl).trans still.symm)
      (fun y j => prior i (by omega) y (Uniform.adjacent q j))).trans eq

/-- It suffices to check idle writes at the boundary and real update
values against the earlier observations in the interior. -/
theorem normalize
    (read : ∀ t x, Uniform.closed s x → η (t+1) x = η t x ∨
       (Uniform.inner s x ∧ ∃ a, sampled M η t x a))
    (t : ℕ) (x : ℤ) (on : Uniform.closed s x) : now M η t x := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    by_cases e : η (t+1) x = η t x
    · exact .inl e
    obtain ⟨q,a,atMost,held,write⟩ := (read t x on).resolve_left e
    have ready : x ∈ free (marching M) (η a) :=
      fun failed => e ((write.trans failed).trans (held t atMost le_rfl).symm)
    exact .inr (write.trans (pending q atMost held ih ready).symm)

/-- A scheduled observation, even one made before the commit date,
suffices when it occurs after the service window opened. -/
theorem service
    (read : ∀ t x, Uniform.closed s x → η (t+1) x = η t x ∨
       (Uniform.inner s x ∧ ∃ a, sampled M η t x a))
    (calls : ∀ x, Uniform.inner s x → ∃ t u, a ≤ u ∧ t < b ∧ sampled M η t x u) :
    Uniform.serves M s η a b := by
  intro x h freeX
  obtain ⟨t,u,au,tb,ut,held,write⟩ := calls x h
  have ready := freeX u au (ut.trans_lt tb)
  exact ⟨t,au.trans ut,tb,write.trans
    (pending h ut held (fun i _ => normalize read i) ready).symm⟩

end
end Gacs.Paper.Uniform.PendingRead
