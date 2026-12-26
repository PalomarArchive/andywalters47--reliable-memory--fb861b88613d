module

public import Gacs.Paper.S17.ThroughHold

/-! G → 16.1. A live nonmember before its return as a member must be an old germ or growth extension, with an actual surviving Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {a' b' : Cell s}

/-- The prior role in a true conversion from a nonmember.
In particular a channel is not a source of members. -/
def beforeFinish (x : Cell s) :=
  (x.kind = .germ ∧ innerAddr s x.addr.val) ∨ ∃ j, x.kind = .growth j

/-- The guards of 19.12 individually exclude a channel,
an outer germ or a doomed letter as a surviving source. -/
theorem converts (no : a'.kind ≠ .member) (arrived : b'.kind = .member)
    (step : switchesAsPrinted a' b') :
    a'.age.val = s.U-1 ∧ b'.age.val = 0 ∧ a'.doomed ≠ true ∧
    beforeFinish a' := by
  rcases step with k|k
  · exact False.elim (no (k.1.trans arrived))
  have l : b'.kind.live := by rw [arrived]; trivial
  have y := finish_survives k l
  have e := k.2
  unfold finishPiece at e
  split at e
  · have m : Kind.latent = b'.kind := congrArg Prod.fst e
    rw [arrived] at m
    contradiction
  rename_i v
  refine ⟨y.1,y.2.1,fun x => v (.inl x),?_⟩
  by_cases d : a'.kind = .germ ∨ ∃ j, a'.kind = .growth j
  · exact d.imp_left fun c => ⟨c,y.2.2.2.1 c⟩
  rw [ite_eq_right d] at e
  exact False.elim (no ((congrArg Prod.fst e).trans arrived))


/-- If the new letter can supply the old side of the final
conversion, the prior letter can too. A real Finish cannot
turn a channel or a shifted outer germ into that source. -/
theorem former (step : switchesAsPrinted a' b')
    (next : b'.kind = .member ∨ beforeFinish b') :
    a'.kind = .member ∨ beforeFinish a' := by
  rcases next with m|edge
  · by_cases d : a'.kind = .member
    · exact Or.inl d
    exact Or.inr (converts d m step).2.2.2
  right
  rcases step with ⟨e,d⟩|cut
  · unfold beforeFinish
    rw [e,d]
    exact edge
  have alive : b'.kind.live := by
    rcases edge with h|⟨j,h⟩
    · rw [h.1]; trivial
    rw [h]; simp [Kind.live]
  have out := (finish_survives cut alive).2.2.2
  rcases out.2 with m|m
  · rcases edge with ⟨g,_⟩|⟨_,g⟩ <;> rw [m] at g <;> contradiction
  rcases edge with ⟨g,_⟩|⟨j,g⟩
  · exact Or.inl ⟨m.trans g,out.1 (m.trans g)⟩
  exact Or.inr ⟨j,m.trans g⟩

namespace Holding
variable (h : Holding A x u v)
include h

/-- A nonmember predecessor of an actually held member has the
right kind and address before its conversion, even if we do
not know which switch actually reached the age cut. -/
theorem prior_role (law : Table A)
    (no : (A.F (A.h x u)).kind ≠ .member)
    (done : (A.F (A.h x v)).kind = .member) :
    beforeFinish (A.F (A.h x u)).toCell := by
  let q (i : ℕ) := (A.F (h.letters i)).toCell
  have pull (i : ℕ) (small : i ≤ h.n)
      (m : (q i).kind = .member ∨ beforeFinish (q i)) :
      (q 0).kind = .member ∨ beforeFinish (q 0) := by
    induction i with
    | zero => exact m
    | succ i ih =>
      exact ih (by omega) (former (law.switch _ _ (h.move i small)) m)
  rw [←h.first] at no ⊢
  rw [←h.last] at done
  exact (pull h.n le_rfl (Or.inl done)).resolve_left no

/-- A displaced nonmember must already be within the paid
number of true lifetime switches of the old-age cut. -/
theorem old (law : Table A)
    (no : (A.F (A.h x u)).kind ≠ .member)
    (done : (A.F (A.h x v)).kind = .member) :
    s.U-1 ≤ (A.F (A.h x u)).age.val+h.n := by
  by_contra! small
  rw [←h.first] at small no
  rw [←h.last] at done
  have rest (n : ℕ) (l : n ≤ h.n) :
      (A.F (h.letters n)).kind ≠ .member ∧
      (A.F (h.letters n)).age.val ≤ (A.F (h.letters 0)).age.val+n := by
    induction n with
    | zero => exact ⟨no,by simp⟩
    | succ n ih =>
      obtain ⟨role,bound⟩ := ih (by omega)
      have inc := law.unit (h.move n l) role
      refine ⟨fun e => ?_,by omega⟩
      have cut := (converts (a':=(A.F (h.letters n)).toCell)
        (b':=(A.F (h.letters (n+1))).toCell) role e (law.switch _ _ (h.move n l))).1
      change (A.F (h.letters n)).age.val = s.U-1 at cut
      omega
  exact (rest h.n le_rfl).1 done

end Holding
end
end Gacs.Paper.Seventeen.Locus

