module

public import Gacs.Paper.Time19.VisibilityGoal

/-! The actual §19.5 unmarked proposal has finite spatial support and
reads through three more lower dwells for the candidate guard. Retain the full current-word lookback,
including the changeover with two different candidate dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {x : ℤ} {h k : History ℤ L.S}
  {t u v : Time} {i : ℕ} (r : Reader s L A)

def Same (s : Level) (h k : History ℤ L.S) (x : ℤ) (t : Time) :=
  ∀ y ∈ Ten.I s.next.B x false, ∀ u, u ≤ t+3*s.high → h y u = k y u

namespace Same
variable (c : Same (L:=L) s h k x t)
include c

theorem flip : Same (L:=L) s k h x t :=
  fun y p u d => (c y p u d).symm

theorem pitch (d : u ≤ t) (on : i < s.Q) : h (Nineteen.place s x i) u = k (Nineteen.place s x i) u := by
  refine c _ ?_ u (d.trans le_self_add)
  have b : (i:ℤ)*s.B ≤ (s.next.B:ℤ) := by
    rw [(limits s).1,Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_right s.B on.le
  have pos := (limits s.next).2.1
  have y : (0:ℤ) ≤ (i:ℤ)*s.B := by positivity
  rw [Ten.in_I]
  simp only [Bool.false_eq_true,ite_false,Nineteen.place]
  omega

theorem row (d : u ≤ t) (on : i < s.Q) :
    stateRow r h x u i = stateRow r k x u i := congrArg r.state (c.pitch d on)

theorem fullAt (d : u ≤ t) (a : Thirteen.full (stateRow r h x u)) :
    Thirteen.full (stateRow r k x u) := by
  refine ⟨⟨fun j b => ?_,fun j b => ?_⟩,fun j b => ?_⟩
  · rw [←c.row r d b];exact a.1.1 j b
  · rw [←c.row r d b,←c.row r d (show j < s.Q by omega)];exact a.1.2 j b
  · rw [←c.row r d b];exact a.2 j b

theorem rowAt (d : u ≤ t) (a : cohort r h x u) : cohort r k x u := by
  refine ⟨c.fullAt r d a.1,fun j b => ?_⟩
  rw [←c.row r d b,←c.pitch d b]
  exact a.2 j b

theorem membersAt (d : u ≤ t) (a : members r h x u) : members r k x u := by
  have f := c.rowAt r d a.cohort
  refine ⟨f.1,⟨f.1.1,fun j b => ?_⟩,f.2⟩
  rw [←c.row r d b,←c.row r d (show j < s.Q by omega)]
  exact a.2.1.2 j b

theorem candidateAt (d : u ≤ t) (a : candidate r h x u) : candidate r k x u := by
  refine ⟨?_,?_,c.rowAt r d a.2.2⟩
  · obtain ⟨j,b,y⟩ := a.1
    refine ⟨j,b,?_⟩
    rcases y with zero|⟨z,⟨l,lt,p⟩,ne⟩
    · exact .inl zero
    refine .inr ⟨z,⟨l,lt,fun q lo hi => ?_⟩,?_⟩
    · rw [←c.pitch (hi.le.trans d) b]
      exact p q lo hi
    rw [←c.pitch d b]
    exact ne
  · intro y hy z le l
    rw [←c y hy z (le.trans (add_le_add_left d _))]
    exact a.2.1 y hy z le l

theorem settledAt (d : u ≤ t) (a : settled r h x u) : settled r k x u := by
  intro z l p
  obtain ⟨m,w⟩ := a z l p
  refine ⟨c.membersAt r (l.trans d) m,?_⟩
  unfold lowRow
  rw [←c.row r (l.trans d) (show s.Q/2 < s.Q by have := (stages s).1;omega)]
  exact w

theorem patientAt (d : u ≤ t) (a : patient r h x u) : patient r k x u := by
  intro z l p
  obtain ⟨m,w⟩ := a z l p
  refine ⟨c.membersAt r (l.trans d) m,?_⟩
  unfold lowRow
  rw [←c.row r (l.trans d) (show s.Q/2 < s.Q by have := (stages s).1;omega)]
  exact w

theorem anchorAt (d : u ≤ t) (a : Nineteen.anchor r h x u) : Nineteen.anchor r k x u := by
  rcases a with h₀|⟨m,w⟩
  · refine .inl ?_
    rintro ⟨z,l,g,p⟩
    exact h₀ ⟨z,l,g,c.flip.candidateAt r (l.le.trans d) p⟩
  refine .inr ⟨c.membersAt r d m,?_⟩
  unfold highRow
  rw [←c.row r d (show s.Q/2 < s.Q by have := (stages s).1;omega)]
  exact w

theorem capturedAt (d : u ≤ t) (a : captures r h x u) : captures r k x u := by
  obtain ⟨m,z,y,l,h₀,p,g,n⟩ := a
  refine ⟨c.candidateAt r d m,c.settledAt r d z,y,l,h₀,c.candidateAt r (l.trans d) p,
    c.anchorAt r (l.trans d) g,?_,c.patientAt r d n.2⟩
  intro q first last cand set
  have le := last.le.trans d
  exact n.1 q first last (c.flip.candidateAt r le cand) (c.flip.patientAt r le set)

theorem supportedAt (d : v ≤ t) (a : supported r h x u v) : supported r k x u v := by
  refine ⟨c.capturedAt r (a.2.1.trans d) a.1,a.2.1,a.2.2.1,?_⟩
  intro z l
  obtain ⟨j,p,q,e,f⟩ := a.2.2.2 z l
  exact ⟨j,p,q,e,c.candidateAt r (q.trans (l.2.trans d)) f⟩

theorem commitsAt (d : v ≤ t) : commits r h x v = commits r k x v := by
  ext j
  rw [in_commits,in_commits]
  exact ⟨c.supportedAt r d,c.flip.supportedAt r d⟩

theorem fromAt (d : v ≤ t) : fromRow r h x v = fromRow r k x v := by
  have same := c.commitsAt r d
  unfold fromRow retained
  rw [same]
  split
  · rename_i p
    have le := ((in_commits r k x).mp (Finset.max'_mem _ p)).2.1.trans d
    apply congrArg (content r.tracks)
    funext j
    exact c.pitch le j.isLt
  rfl

theorem choicesAt : choices r h x ⌊t⌋₊ = choices r k x ⌊t⌋₊ := by
  ext j
  rw [in_choices,in_choices]
  exact ⟨fun e => ⟨e.1,e.2.1,c.candidateAt r e.1 e.2.2⟩,
    fun e => ⟨e.1,e.2.1,c.flip.candidateAt r e.1 e.2.2⟩⟩

theorem bareAt : bare r h x t = bare r k x t := by
  unfold bare
  rw [c.choicesAt r]
  split
  · rename_i p
    exact c.fromAt r ((in_choices r k x).mp (Finset.max'_mem _ p)).1
  rfl

end Same
end
end Gacs.Paper.Frontier.Time19
