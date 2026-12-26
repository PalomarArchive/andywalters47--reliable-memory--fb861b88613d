module

public import Gacs.Paper.S17.ApertureEntry
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Reduce Watch-depth to the first unaccounted link by a surviving old member. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Rims j.s}

/-- The only remaining rear obligation concerns an earlier
survivor inside the opening. It applies to the first failing
link behind a working donor, while the actual target is still
missing. Grants and previously settled links are excluded. -/
def inherited (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) :=
  ∀ k, k < r.length → workingAt j.A x r a k → missingAt j.A x r a k →
  ∀ t, rounds j.A a k ≤ t → t ≤ rounds j.A a (k+1) →
  ∀ n < k, n < delta →
    (∀ m < n, rearRow j.A x r k m t) →
    (∃ m ≤ n, member j.A (Seventeen.baseAt j.A x (r.behind k m)) a) →
    ¬j.priorPair x a t b (rearIndex r k n) →
    j.heldPair x t (rearIndex r k n)

/-- In an opening no longer than the depth check, the row behind the last
watched member is an exterior link. -/
theorem far_backing (L : 2 ≤ r.L) (len : r.length ≤ delta)
    (room : rounds j.A a r.length ≤ b)
    (outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc a b, j.heldPair x t k) :
    ∀ k, k < r.length → ∀ t, rounds j.A a k ≤ t → t ≤ rounds j.A a (k+1) →
      (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A x r k delta t := by
  intro k turn t start last inner
  have end' := last.trans ((earlier _ _ turn).trans room)
  have first : a ≤ t := le_self_add.trans start
  exact heldPair.rear_far turn inner (outside _ (rear_index_far (j:=j) turn inner)
    (outside_rear L (turn.le.trans len)) _ ⟨first,end'⟩)

/-- An exterior retrograde link is already accounted for. At any
other first failed link, backtrack only to original inhabitants of
this turn's interior. -/
theorem paid_backing (f : funded j.s) (safe : j.watchedRow x a b)
    (stay : Retained j.A x a b)
    (age : ∀ n, r.L ≤ n → n < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x n) a b)
    (L : 2 ≤ r.L)
    (room : rounds j.A a r.length ≤ b)
    (outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc a b, j.heldPair x t k)
    (owners : j.inherited x r a b) : j.backingAt x a r := by
  intro k turn seen gone t start last n short
  have end' := last.trans ((earlier _ _ turn).trans room)
  have first : a ≤ t := le_self_add.trans start
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have index := rear_index (j:=j) turn short
    refine heldPair.rear turn short ?_
    rcases le_or_gt k n with old|new
    · exact outside _ index (outside_rear L old) _ ⟨first,end'⟩
    have prior (m) (low : m < n) := ih m low (low.trans short)
    by_cases ready : j.priorPair x a t b (rearIndex r k n)
    · exact ready.paid f safe stay index end'
    refine owners k turn seen gone t start last n new short prior ?_ ready
    by_contra! none
    have full (m) (h : m ≤ n) :
        member j.A (Seventeen.baseAt j.A x (r.behind k m)) t := by
      cases m with
      | zero =>
        rw [show r.behind k 0 = r.addr k by simp [Rims.behind]]
        obtain ⟨u,au,ut,active⟩ := seen
        exact stay.stays _ (r.on_grid turn) u au ((ut.trans start).trans end')
          active t (ut.trans start) end'
      | succ m => exact (prior m h).2.1
    exact ready (.inl (rear_receipt f safe stay age turn gone start last end' new none full))
end Stage

end
end Gacs.Paper.Frontier
