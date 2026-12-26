module

public import Cont.Weakland
public import Cont.Window
public import Gacs.Paper.Frontier.Dye
public import Gacs.Paper.Frontier.Landing
public import Gacs.Paper.Frontier.Prelude

/-! **The land of an arm on the actual stage.** The arm theorems (`Weakland`) are stated for a medium with a law `Law`. Here
their inputs which do not depend on the place are read off a stage: the birth sources, the first word of a newborn, the
vacancy rule, the ratio of the dwells, and the reduction of a real time to a date.

WARNING. `Law` contains the CANDIDATE request and dormant rules (R1-R3), which the present machine does not have. So on the
present library a hypothesis `L : Law j.s j.M` with `L.cell = j.cell` is not expected to hold, and what is derived from it says
nothing about the present machine. The lemmas of this file which do not mention `L` hold for the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {a N m n : ℕ} {q u : Time}

/-- **The first word of a birth on a clean site.** -/
theorem stage_word (late : j.M.P.upper < u) (g : guard j.M j.h y u true) (e : Ten.birth j.M.L j.h y u) :
    plainWord (j.data y u) := by
  obtain ⟨v,l,step⟩ := j.late_valid late g e
  obtain ⟨w,m,off⟩ := e.2
  obtain ⟨i,c,f⟩ := j.allowed step
  have vac : i.center.2.kind = .vac := by
    rw [c,left_unique l m]
    exact by_contradiction fun g => off ((p.present j.n _).mpr g)
  have nv := (p.present j.n _).mp e.1
  have b := plain_birth f vac nv
  exact ⟨f.canonical vac nv,(f.fresh vac nv).2.2.2,b.1,b.2⟩

/-- **A birth on a clean site is issued or isolated**, in the words of the law. -/
theorem stage_source (L : Law j.s j.M) (cell : L.cell = j.cell) (late : j.M.P.upper < u) (g : guard j.M j.h y u true)
    (e : Ten.birth j.M.L j.h y u) :
    (∃ i, issuedBy L j.h y u i) ∨ Ten.isolatedBefore j.M.L j.M.B j.h y u := by
  rcases j.sourced_at late g e with ⟨i,⟨c,v,l,on,k⟩,dye⟩|k
  · refine .inl ⟨i,c,v,l,on,?_,?_⟩ <;> rw [cell]
    · exact k
    · exact dye v l
  · exact .inr k

/-- Between two dates every configuration is the one at a date. -/
theorem at_date (l : date a m ≤ q) (h : q ≤ date a n) : ∃ i, m ≤ i ∧ i ≤ n ∧ date a i ≤ q ∧ ∀ y, j.h y q = j.h y (date a i) := by
  have lo : a+m ≤ ⌊q⌋₊ := Nat.le_floor l
  have hi : ⌊q⌋₊ ≤ a+n := by
    have := Nat.floor_le_floor h
    unfold date at this
    rwa [Nat.floor_natCast] at this
  refine ⟨⌊q⌋₊-a,by omega,by omega,?_,fun y => ?_⟩
  · unfold date
    rw [show a+(⌊q⌋₊-a) = ⌊q⌋₊ by omega]
    exact Nat.floor_le zero_le
  · unfold date
    rw [show a+(⌊q⌋₊-a) = ⌊q⌋₊ by omega]
    exact floor_state (j := j) y q

end
end Gacs.Paper.SteadyBirth
