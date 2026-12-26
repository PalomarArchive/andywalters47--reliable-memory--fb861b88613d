module

public import Gacs.Paper.S17.WholeRead

/-! §20.2. A warm common period persists up to the first high clock on a protected interior column. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} (j : Stage p d)

def warmRow (x : ℤ) (a b : Time) :=
    ∀ t ∈ Set.Icc a b, t < a + 2*j.M.P.upper → members j.r j.h x t

/-- Before any late interior clock, all row sites survive. The two
upper dwells of prior contact suffice for the glue theorem on every
internal edge. Since no site is terminal, none of these links straddles a cut. -/
theorem whole_joint {i : ℕ} (f : Gap15.funded j.s) (inside : 0 < i ∧ i+1 < j.s.Q)
    (warm : a+2*j.M.P.upper ≤ t) (safe : j.pitchGuard x a t)
    (seen : ∀ w ∈ Set.Ico a t, members j.r j.h x w)
    (young : ∀ w ∈ Set.Ico a t, j.belowAt x i w) :
    members j.r j.h x t := by
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have span : a+j.M.P.upper ≤ t :=
    le_trans (by rw [two_mul]; exact add_le_add_right le_self_add _) warm
  have first := (lt_add_of_pos_right a pos).trans_le span
  have sur (k : ℕ) (h : k < j.s.Q) := j.whole_survives inside h span safe seen young
  have run (k : ℕ) (h : k < j.s.Q) : MemberRun j.A (Nineteen.place j.s x k) a t := by
    refine ⟨j.ground,first.le,?_,safe k h⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|b
    · exact (sur _ h).1
    exact ((seen w ⟨l,b⟩).2.2 k h).2
  have lives (k : ℕ) (h : k < j.s.Q) : (stateRow j.r j.h x t k).kind.live := by
    have m : (stateRow j.r j.h x t k).kind = .member := (sur k h).1
    rw [m]; trivial
  have bond (k : ℕ) (h : k+1 < j.s.Q) :
      siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true := by
    have link := j.glue_at (r:=true) f (run k (Nat.lt_of_succ_lt h))
      (by rw [(j.pitch_next x k).1]; exact run _ h) warm
      (fun w y => by rw [(j.pitch_next x k).1]; exact (seen _ y).1.1.2 k h)
    rw [(j.pitch_next x k).1] at link
    exact link
  refine ⟨⟨⟨lives,bond⟩,?_⟩,⟨⟨lives,bond⟩,?_⟩,fun k h =>
    ⟨(j.ground.letters _ (lives k h)).1,(sur _ h).1⟩⟩
  · intro k h
    exact ((run k h).fixed (j.table f)).trans ((seen _ ⟨le_rfl,first⟩).1.2 k h)
  intro k h
  rcases (bond k h).2.2.1 with old|cross
  · exact old.1
  rcases cross.crossing with h₀|h₁
  · exact False.elim ((sur _ h).2.ne h₀.2.2)
  exact False.elim ((sur k (Nat.lt_of_succ_lt h)).2.ne h₁.2.2)

/-- Row induction on the actual lower history needs initial membership
for only two upper dwells. Thereafter one interior clock and clean reads
suffice, including the first date that clock reaches the terminal band. -/
theorem whole_until {i : ℕ} (f : Gap15.funded j.s) (inside : 0 < i ∧ i+1 < j.s.Q)
    (warm : j.warmRow x a b) (safe : j.pitchGuard x a b)
    (young : ∀ w ∈ Set.Ico a b, j.belowAt x i w)
    (date : t ∈ Set.Icc a b) : members j.r j.h x t := by
  let P := fun c : Config ℤ j.L.S => members j.r (fun z _ => c z) x 0
  refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ date
  intro u h old
  rcases lt_or_ge u (a + 2*j.M.P.upper) with before|after
  · exact warm u h before
  exact j.whole_joint f inside after (fun k r w z => safe _ r w ⟨z.1,z.2.trans h.2⟩)
    old (fun w z => young w ⟨z.1,z.2.trans_le h.2⟩)

end Stage

end
end Gacs.Paper.Frontier
