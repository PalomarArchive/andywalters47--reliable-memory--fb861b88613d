module

public import Gacs.Paper.S15.YoungStep

/-! The age-zero stopping possibility
in step 1.1 of the Running Gap proof.
Keep original vertices and the specific
first endangering step. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event}

def firstCut (p : Event) (ps : List Event) (q : Event) :=
  ∃ i j ls us, ps = ls ++ j::us ∧
    Chain (fun a b => routeStep A a b ∧ ¬underflow A a b) p ls i ∧
    routeStep A i j ∧ underflow A i j ∧ Chain (routeStep A) j us q

/-- A germ entering a segment with
enough remaining age to last to its end
either remains a germ within the required
bound, or we produce the first exact
backward-cut edge of this path. -/
theorem germ_path (g : Grid A) (v : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (routeStep A) p ps q) (i : (atCell A p).kind = .germ)
    (k : (atCell A p).age.val+ps.length < s.U) :
    ((atCell A q).kind = .germ ∧ (atCell A q).age.val ≤ (atCell A p).age.val+ps.length) ∨
      firstCut A p ps q := by
  induction h with
  | nil => exact Or.inl ⟨i,by simp⟩
  | @step p u q ps e d ih =>
    rw [List.length_cons] at k ⊢
    by_cases a : underflow A p u
    · exact Or.inr ⟨p,u,[],ps,rfl,.nil _,e,a,d⟩
    obtain ⟨b,c⟩ := (germ_step A g v r f e i (by omega)).resolve_right a
    rcases ih b (by omega) with ⟨m,l⟩|⟨x,y,ls,us,h,t,w,z,j⟩
    · exact Or.inl ⟨m,by omega⟩
    exact Or.inr ⟨x,y,u::ls,us,by simp [h],.step ⟨e,a⟩ t,w,z,j⟩

def oldEnd (k L : ℕ) (q : Event) :=
  (atCell A q).kind = .germ → k+9*L*p₂ ≤ (atCell A q).age.val

/-- A zero-age start on a P₂ of the
printed length conflicts with the endpoint
condition unless there is a specific reverse
cut. No p₁ estimate is needed. -/
theorem seed_case (g : Grid A) (v : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (routeStep A) p ps q) {k L : ℕ}
    (i : 2*k+9*L*p₂ < 2*s.U) (e : oldEnd A k L q)
    (w : 2*ps.length < 9*L*p₂) (b : seed A p) : firstCut A p ps q := by
  obtain ⟨⟨t,_⟩,d,_⟩ := birth_data A b
  apply (germ_path A g v r f h t (by omega)).resolve_left
  rintro ⟨l,m⟩
  have z := e l
  omega

/-- In particular, no reverse cut is
possible on a chain of actual parent steps
or ordinary 13.3 age increments. Horizontal
and Heal-sync cases remain separate. -/
theorem no_reverse_regular (h : transfers A p q ∨
    ∃ u w, (u : Ten.Input (Cell s)).center = atCell A p ∧
      (atCell A q).age = (march u w).1.age) :
    ¬underflow A p q := by
  rintro ⟨_,⟨a,b⟩,_⟩
  have k := long_age s
  rcases h with h|⟨u,w,e,z⟩
  · have d := (offset_zero _ _).mp (age_copy A h)
    rw [d] at a; omega
  change (atCell A p).age.val = 0 at a
  change (atCell A q).age.val = _ at b
  rw [←e] at a
  rw [z] at b
  have t := march_amount u w
  omega

end
end Gacs.Paper.Fifteen
