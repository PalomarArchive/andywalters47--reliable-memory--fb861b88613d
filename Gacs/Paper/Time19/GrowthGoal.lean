module

public import Gacs.Paper.Time19.First

/-! §§21.10–11. The span of time in which germs are followed, and the home which is followed. The place of a home
can be used again after the home has gone. `born` is a date at which the central cell of the home is not
a germ and after which the home which we mean begins (0 for a home which is followed from the start). The cells at distance d belong to
it from the date `wave born d` on: until then the rests of an older home at the same place have gone, and the new home
is not so large yet. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {δ : ℝ}

def wave (j : Stage p δ) (b d : ℕ) : ℕ := if b = 0 then 0 else b + 4096*d*upper p.plan.R j.n

/-- The place of the cell with address i in the home whose central cell is at c. -/
def spot (j : Stage p δ) (c : ℤ) (i : Address j.s) : ℤ := c + (i.val-center j.s)*j.s.B
def dist (j : Stage p δ) (i : Address j.s) : ℕ := (i.val-center j.s).natAbs
def shownAt (j : Stage p δ) (c : ℤ) (i : Address j.s) (t : Time) :=
  (j.data (spot j c i) t).kind = .germ ∧ (j.data (spot j c i) t).core.val.addr.val = i.val

structure Fresh (j : Stage p δ) (c : ℤ) (b : ℕ) : Prop where
  off : ∀ i, ¬shownAt j c i (wave j b (dist j i))
  before : ∀ i, 2 ≤ dist j i → ∀ t : Time, wave j b (dist j i-1) ≤ t+2048*j.s.high → t ≤ wave j b (dist j i) →
    ¬shownAt j c i t
  still : ∀ i, dist j i = 0 → ∀ t : Time, b ≤ t → t ≤ wave j b 2 → shownAt j c i t →
    (∀ r, ((j.data (spot j c i) t).ends r).val = i.val) ∧ (j.data (spot j c i) t).core.val.age.val ≤ 100000
  rest : ∀ i, dist j i = 1 → ∀ t : Time, b ≤ t → t ≤ wave j b 1 → shownAt j c i t →
    200000 ≤ (j.data (spot j c i) t).core.val.age.val

structure Round (g : Goal) where
  j : Stage (installed g) g.val
  x : ℤ
  waiting : j.w ∈ Lift21.pending j.trial (installed g).orbit j.n x
  stop : Time
  time : stop ≤ byFinish (installed g).plan j.n
  early : stop ≤ 2*((j.s.plan.R*j.s.next.P*j.s.Q:ℕ):Time)*j.s.high
  root : ℤ
  born : ℕ
  fresh : born ≠ 0 → Fresh j root born

end
end Gacs.Paper.Frontier.Time19.Chase
