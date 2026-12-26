module

public import Gacs.Paper.S17.Relight.SlowGoal

/-! §17.2. An exposed surviving member must see a real sibling. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}


/-- Use the full marking clock first, then the two-phase clearance
clock. The hypothesis is a retained member at an ordinary pitch,
not a permanent partner, loan or clock trace. -/
theorem contact_in (test : FrontTests j.A x a b)
    (run : MemberRun j.A x a b) (early : a ≤ u)
    (room : u+3200300*j.s.high ≤ b)
    (openSide : ∀ t ∈ Set.Icc u (u+3200300*j.s.high),
      ¬endCell dir (j.A.F (j.A.h x t)).toHead) :
    ∃ t ∈ Set.Icc u (u+3200300*j.s.high), j.contact x dir t := by
  by_contra! blank
  have exposed₀ (t) (h : t ∈ Set.Icc u (u+3200300*j.s.high)) :
      anyExposed (Control.read (j.readControl x t)) := by
    have h' : t ∈ Set.Icc a b := ⟨early.trans h.1,h.2.trans room⟩
    refine ⟨dir,run.active h',?_,?_⟩
    · intro pair
      exact blank t h (portal_pair (A:=j.A) (portal:=j.portal)
        (x:=x) (b:=t) (fun _ => rfl) pair)
    change ¬legitimate (atCell j.A ⟨x,t⟩) dir
    have m : (atCell j.A ⟨x,t⟩).kind = .member := run.live _ h'
    simp only [legitimate,m,Kind.extension]
    simp [atCell,openSide t h]
  have near₀ : u+3200007*j.s.high+266*j.s.high ≤ u+3200300*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨t,h,low⟩ := must_unmark
    (run.during (early.trans le_self_add) (le_self_add.trans near₀) room)
    near₀ (fun t h => exposed₀ t ⟨le_self_add.trans h.1,h.2⟩)
  have arc : Locus.ServiceArc j.fields x u t := by
    refine ⟨j.ground,rfl,j.writes,j.clearClock.active,?_,?_⟩
    · exact fun z c => run.live z ⟨early.trans c.1,c.2.trans (h.2.trans room)⟩
    exact fun z c => Support.inspect test (early.trans c.1) (c.2.trans (h.2.trans room))
  have hot : j.flagged x t = true := arc.marked
    (fun z c => Or.inl (by
      have l := exposed₀ z ⟨c.1,c.2.trans h.2⟩
      let w := Fields.nearby (A:=j.A) x z
      apply (Control.any_masked (j.take w)).mp
      rw [Control.masked_eq]
      exact Eq.mpr (congrArg (fun y => anyExposed (Control.read y)) (p.ports j.n w)) l)) h.1
  exact Bool.noConfusion (low.symm.trans hot)

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
