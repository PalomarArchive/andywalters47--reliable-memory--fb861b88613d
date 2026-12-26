module

public import Gacs.Paper.S17.FinalGap

/-! §17.2. Resolve all earlier contacts before isolating the exceptional physical pair. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- Before using a beam argument, extract the two complete
sibling intervals on the entire charged contact window. If
the disputed pair had joined even momentarily in the first
2772 upper dwells, it would already be an earlier bond. -/
theorem StripOn.divided (g : StripOn j x r a b)
    (f : funded j.s) (lips : mature j x r a b)
    (front : Crossing j.A j.issuer j.portal x r a b)
    (gap : r.L < r.R)
    (width : rounds j.A a r.length+2772*j.s.high = t)
    (room : t+2*j.s.high ≤ b)
    (cut : seamAt j.A x r a t k)
    (lost : ¬j.earlierBond x k a t b) :
    Divided j x r (rounds j.A a r.length) t b k := by
  let d := rounds j.A a r.length
  have dt : d ≤ t := le_self_add.trans width.le
  have first : seamAt j.A x r a d k := by
    refine ⟨cut.1,cut.2.1,cut.2.2.1,?_⟩
    rintro ⟨u,ud,z⟩
    exact cut.2.2.2 ⟨u,ud.trans dt,z⟩
  have full := g.full f front
  have tb : t ≤ b := le_self_add.trans room
  have all (w : Time) (h : w ∈ Set.Icc d b) :=
    front.placed j.fills j.writesFace (j.protocol f) h.1 h.2
  refine ⟨cut.2.1,cut.2.2.1,cut.1,width,tb,all,?_,?_⟩
  · intro w h n on ne
    by_cases out : n+1 < r.L ∨ r.R ≤ n
    · exact (g.old n on out _ ⟨full.duration.trans h.1,h.2⟩).2.2
    have pay : entryEdge j.A x a d n := by
      by_contra no
      exact ne (full.unique (j.protocol f) ⟨on,by omega,by omega,no⟩ first)
    exact grant_carries f g.inspect g.current on pay h.1 h.2
  intro w h seen
  have occupants := all w ⟨h.1,h.2.trans tb⟩
  exact lost (g.was_joined f lips gap cut.2.1 cut.2.2.1 (full.duration.trans h.1)
    ⟨(occupants _ (Nat.lt_of_succ_lt cut.1)).1,(occupants _ cut.1).1,seen⟩ h.2
    ((add_le_add_left h.2 _).trans room))
end Chain
end Stage

end
end Gacs.Paper.Frontier
