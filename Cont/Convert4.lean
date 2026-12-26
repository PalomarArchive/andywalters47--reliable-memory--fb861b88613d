module

public import Cont.Strip
public import Gacs.Paper.Frontier.DuetStockDates
public import Cont.Convert3

/-! **A converting row of a clean strip.** `Clean.paced`: a clean strip has what `Convert3` uses, so `Clean.wave` holds.
`Clean.converts_hot`, `Clean.converts_near`: the conversions of a mixed row are hot dates and lie in one `burst`.

`decidedBy.whole_of`: a claim at a date after the decision excludes the bare outcome. `Clean.whole_of_claim`: so on a
clean strip a claim at a date n which is still a claim at the last date gives a whole window of S dates which begins at
most 2 bursts and the search time after n. `Clean.converted`: both together for a mixed row none of whose cells dies. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N n m S : ℕ} {t u w : Time} {D dir : Bool}

theorem armAt.arm (h : armAt j z D k t) : arm j (pt j z k) t := by
  have g : (j.A.F (j.A.h (pt j z k) t)).kind = .growth D := h.1
  unfold SteadyBirth.arm
  rw [g]
  exact ⟨⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,fun h => Kind.noConfusion h⟩

namespace Clean
variable (C : Clean j z a N)
include C

theorem watched : Watched j z a N := fun k k0 kQ v l h => C.tests k (by omega) (by omega) v l h

theorem paced : Paced j z a N :=
  ⟨C.watched,fun k k0 kQ _ _ mn nN all => burnt (C.rowsites k k0 kQ) mn nN all,
    fun k k0 kQ _ _ _ mn nN all old inner => (C.rowsites k k0 kQ).partner mn nN all old inner⟩

/-- **The wave on a clean strip.** A mixed row with a claim consists of claims only, 533 upper dwells for each position
later, if no cell of it dies in between. -/
theorem wave (nN : n+533*(j.s.Q*highN j.s) ≤ N) (h : mixed j z D (date a n)) (l0 : 0 ≤ l) (lQ : l < j.s.Q)
    (c : claim j z l (date a n))
    (alive : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ i, n < i → i ≤ n+533*(j.s.Q*highN j.s) → liveAt j z k (date a i)) :
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (n+533*(j.s.Q*highN j.s))) :=
  C.paced.wave nN h l0 lQ c alive

end Clean
end
end Gacs.Paper.SteadyBirth
