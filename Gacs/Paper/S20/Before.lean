module

public import Gacs.Paper.S19.Scheme
public import Gacs.Paper.S14.Observation

/-! Consumer F, 20.2, 20.3 and 20.7.
Inside the actual guard the first occupied
switch is a member snapshot of the same
date. Its decoded state remains the left
state of the following transition. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)
    {x : ℤ} {a u v : Time} {j : Bool}

def times (s : Level) := Eleven.period s.plan.large (s.n+1)

def guarded (x : ℤ) (a : Time) (j : Bool) :=
  Ten.clear A.L s.next.B s.next.high (decoded r h) x a j

def paired (x : ℤ) (a u v : Time) :=
  Ten.dates12 A.L (times s) (decoded r h) x a u v

def prior (x : ℤ) (u : Time) :=
  candidate r h x u ∧ Nineteen.accepted r.tracks (Nineteen.block s L h x u) ∧
    decoded r h x u = fromRow r h x u

/-- The decoder's full lookback is
shorter than one upper work period,
even at the first charged scale. -/
theorem look_fits (level : Level) : (Nineteen.lookback level:Time) ≤ level.next.high := by
  let f := level.plan
  let n := level.n
  have e : 2 * Q f.R n ≤ hiFactor f.R n := by
    have p : 1 ≤ P f.R n + 1 := by omega
    have l : 2 ≤ f.R := by have := f.large; omega
    exact (Nat.mul_le_mul_right _ l).trans
      ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_right _ _))
  change (↑(2*Q f.R n * upper f.R n:ℕ):Time) ≤ ↑(upper f.R (n+1))
  rw [upper,mul_comm (upper f.R n)]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ e)

/-- Every pair or birth date in the
central two periods has a full mark-free
upper lookback inside the actual W guard. -/
theorem clear_prior (g : guarded r h x a j) (l : a ≤ u) (k : u ≤ a+2*s.next.high)
    (z : Time) (b : z ≤ u) (q : u < z+Nineteen.lookback s) :
    ¬marked s L h x z := by
  intro y
  have p : a < z+2*s.next.high :=
    l.trans_lt (q.trans_le (add_le_add_right ((look_fits s).trans
      (by rw [two_mul]; exact le_self_add)) _))
  have t : z ≤ a+3*s.next.high := b.trans (k.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  exact g _ ⟨p,t⟩ ⟨x,Ten.center_in (limits s.next).2.1 _ _,(marked_iff r h x z).mpr y⟩

def protectedReads :=
  ∀ x t, Nineteen.observed r h x t → unobstructed r h x t

/-- Every observation needed to recognize an occupied switch
is in the direct guard, whether the outer test is wide or direct.
Only endpoints in the decoded lookback are used. -/
theorem read_prior (safe : protectedReads r h)
    (g : guarded r h x a j) (l : a ≤ u) (k : u ≤ a+2*s.next.high)
    (z : Time) (b : z ≤ u) (q : u < z+Nineteen.lookback s) :
    ¬marked s L h x z ∧ unobstructed r h x z := by
  refine ⟨clear_prior r h g l k z b q,safe x z ⟨a,?_,l.trans_lt q,b.trans k⟩⟩
  cases j
  · exact g
  rintro t p ⟨y,e,k⟩
  exact g t p ⟨y,Ten.smaller _ _ e,k⟩

/-- The first recorded date of a
qualifying pair is a switch inside the
test even at the special zero anchor. -/
theorem first (p : paired r h x a u v) : a ≤ u ∧ switch (decoded r h) x u := by
  have q := p.1
  split at q
  · rename_i e
    exact ⟨by rw [e.1,q],Or.inl q⟩
  exact ⟨q.1.le,q.2.1⟩

/-- The first date is occupied and
comes from the same-date clean colony
snapshot, with all packets accepted. -/
theorem snapshot (d : discrete h) (safe : protectedReads r h) (g : guarded r h x a j) (p : paired r h x a u v) :
    prior r h x u := by
  have f := first r h p
  exact at_switch r h d p.2.1 f.2
    (read_prior r h safe g f.1 (p.2.2.1.1.le.trans p.2.2.2))

/-- Until the next switch this entire
decoded value is unchanged, including
its Rand and its deterministic fields. -/
theorem unchanged (d : discrete h) (p : Seven.nextSwitch (decoded r h) x u v) :
    leftValue (decoded r h) x v (decoded r h x u) := by
  refine ⟨u,p.1,?_⟩
  intro t a' k
  by_contra e
  obtain ⟨z,l,g,j'⟩ := change_between (right_discrete (decoded_grid r h d)) a'.le e
  exact k.not_ge ((p.2.2 z l j').trans g)

end
end Gacs.Paper.Twenty
