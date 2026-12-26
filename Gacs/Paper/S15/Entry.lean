module

public import Gacs.Paper.S15.Residual

/-! For an original vertex that enters
the gap in step 1.1, apply the right-age
estimate of part 4 to the suffix actually
traversed. This does not assume a valid
extension at a nonvertex. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p i q : Event} {ps ls us : List Event} {k L : ℕ} {x : Time}

/-- P.154. An entry at a genuine vertex
forces the backward cut exception when
the endpoint satisfies the required age
test. The strong right-age bound used
here is exactly the one in part 4, p.158. -/
theorem entry_case (g : Grid A) (v : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (routeStep A) p ps q) (b : TraceBudget A p ps q)
    (d : 2*k+9*L*p₂ < 2*s.U) (a : 0 < L) (w : q.t ≤ x+L*tau p₂ A.M.P.upper)
    (o : oldEnd A k L q) (e : (atCell A p).kind = .germ) (t : rightAgeAt A x k p) :
    firstCut A p ps q := by
  have y : 2*A.M.P.upper ≤ 3*A.M.P.lower := by rw [g.period]; norm_num [Ten.one]
  have c := room_after A t b (weaken h (fun _ _ _ => grid_charge A g _ _)) y w a
  apply (germ_path A g v r f h e (by omega)).resolve_left
  rintro ⟨k,l⟩
  have t := o k
  omega

/-- Every original vertex of a chain
supplies a prefix and suffix on exactly
the same ordered list, with no new links. -/
theorem at_vertex {E : Event → Event → Prop}
    (h : Chain E p ps q) (a : vertex p ps i) :
    ∃ ls us, ps = ls++us ∧ Chain E p ls i ∧ Chain E i us q := by
  induction h with
  | nil p =>
    have e : i = p := by simpa [vertex] using a
    subst p
    exact ⟨[],[],rfl,.nil _,.nil _⟩
  | @step p j q ps e d ih =>
    rcases List.mem_cons.mp a with a|a
    · subst i
      exact ⟨[],_,rfl,.nil _,.step e d⟩
    obtain ⟨l,u,m,b,c⟩ := ih a
    exact ⟨j::l,u,by simp [m],.step e b,c⟩

/-- An original suffix inherits the
entire Δ+1 budget without assuming that
the suffix has itself been chosen as a
separate trace-back path. -/
theorem keep_budget (h : TraceBudget A p (ls++us) q)
    (l : Chain (routeStep A) p ls i) (t : Chain (routeStep A) i us q) :
    TraceBudget A i us q := by
  refine ⟨weaken t ?_,?_⟩
  · rintro _ _ (e|e)
    · exact row_link A e
    exact Or.inl (Or.inr (Or.inl e.1))
  have k := h.2
  rw [joined_missed A l] at k
  omega

end
end Gacs.Paper.Fifteen
