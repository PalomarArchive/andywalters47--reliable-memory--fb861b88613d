module

public import Gacs.Paper.S17.ApertureAdvert

/-! §17.2. A visible rival comes from an actual observed physical column. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
/-- The side facing the right of a waiting target cannot
manufacture a Member wish from an absent or masked port. -/
theorem actual_rival (present : j.M.L.present (j.h x t))
    (occ : ((localView j.portal j.h x t).side true).kind ≠ .vac)
    (wish : ((localView j.portal j.h x t).side true).wish false = .member) :
    ∃ z, x < z ∧ z < x+2*j.M.B ∧ seenLetter j.M.L (j.h z t) ∧
       (j.portal.repair (j.h z t)).wish false = .member := by
  let view := Ten.neighborhood j.M.L j.M.B (atTime j.h t) x
  have seen : seenLetter j.M.L (view.side true) := by
    by_contra off
    have vacant : (j.portal.repair j.M.L.vacancy.vac).kind = .vac := by
      by_contra fail
      rw [←j.portal.kind] at fail
      exact (j.portal.visible _).mpr fail j.M.L.vacancy.empty
    change (j.portal.repair ((ports j.M.L view).side true)).kind ≠ .vac at occ
    simp [ports,off,vacant] at occ
  have act : ∃ z, Ten.neighbor j.M.L j.M.B (atTime j.h t) x true z := by
    by_contra off
    have empty : view.side true = j.M.L.vacancy.vac :=
      congrArg Prod.fst (Ten.port_of_absent j.M.L off)
    rw [empty] at seen
    exact seen.1 j.M.L.vacancy.empty
  obtain ⟨z,h⟩ := act
  have eq := Ten.port_of_neighbor j.M.L (j.ground.regular.legal t) h
  have side := (unchanged j.M.L view true present seen).1
  change (j.portal.repair ((ports j.M.L view).side true)).wish false = .member at wish
  have id : view.side true = j.h z t := congrArg Prod.fst eq
  rw [side,id] at wish
  rw [id] at seen
  exact ⟨z,h.2.2.1.1,h.2.2.1.2,seen,wish⟩
end Stage

end
end Gacs.Paper.Frontier
