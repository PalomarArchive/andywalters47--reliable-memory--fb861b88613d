module

public import Gacs.Paper.S17.ClockContact

/-! 17.2 → paired physical columns. Prove fixed addresses and preserve the bit from the actual decision at the only call able to change it. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

/-- The physical member color at a call, including a reset.
No condition is imposed on the program's result track. -/
def retainedBit (x : ℤ) (a b : Time) :=
  ∀ t ∈ Set.Ioc a b, ∀ u, PhysicalRead j.A x u t →
    member j.A x u → member j.A x t →
    (j.markAt x t).color = (j.markAt x u).color

theorem retained : j.retainedBit x a b := by
  intro t _ u act l m
  have w := j.physical (atTime j.A.h u) x _ act.called
  change (j.cell (j.A.h x u)).2.kind = .member at l
  change (j.cell (j.A.h x t)).2.kind = .member at m
  exact w.live_hue (by change (j.cell (j.A.h x u)).2.kind.live; rw [l]; trivial)
    (by rw [m]; decide)

/-- The member kind of the physical record forces an interior
address, including on all initial and final rows. -/
theorem registered (h : member j.A x u) : regularMember (j.markAt x u).toCell := by
  have v : Twelve.legal (j.markAt x u).toHead := (j.cell (j.A.h x u)).2.core.property
  exact ⟨h,(inner_iff x _).mp ((placed x _ v).1 h)⟩

/-- A member kept throughout a time interval preserves its full
address through the modulo operation in every possible Finish. -/
theorem stored (fund : Gap15.funded j.s) (r : MemberRun j.A x a b)
    (l : a ≤ u) (h : u ≤ b) : (j.markAt x u).addr = (j.markAt x a).addr := by
  have z : MemberRun j.A x a u :=
    ⟨r.ground,l,fun v t => r.live v ⟨t.1,t.2.trans h⟩,
      fun v t => r.tests v ⟨t.1,t.2.trans h⟩⟩
  have f := z.fixed (j.table fund)
  have s₀ := (j.registered (r.live a ⟨le_rfl,r.first⟩)).2
  have s₁ := (j.registered (r.live u ⟨l,h⟩)).2
  change (j.markAt x u).addr.val % (j.s.Q:ℤ) = (j.markAt x a).addr.val % (j.s.Q:ℤ) at f
  rw [Int.emod_eq_of_lt s₀.1 s₀.2,Int.emod_eq_of_lt s₁.1 s₁.2] at f
  exact Subtype.ext f

/-- A continued member always preserves its physical bit. -/
theorem stable_bit (pay : j.retainedBit x a b) (time : t ∈ Set.Ioc a b)
    (act : PhysicalRead j.A x u t) (l : member j.A x u) (m : member j.A x t) :
    (j.markAt x t).color = (j.markAt x u).color :=
  pay _ time _ act l m

/-- Color agreement on every recorded date follows by induction
on the genuine switches of this column alone. -/
theorem earlier_bit {y : ℤ} (g : PairGrid j.A.h x y a b)
    (run : MemberRun j.A x a b) (pay : j.retainedBit x a b) (l : n ≤ g.n) :
    (j.markAt x (g.date n)).color = (j.markAt x a).color := by
  induction n with
  | zero => rw [g.first]
  | succ n ih =>
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le l))
    by_cases c : j.A.h x (g.date (n+1)) = j.A.h x (g.date n)
    · unfold markAt
      rw [c]
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g run l c
    have at₀ := g.point (Nat.le_of_succ_le l)
    have at₁ := g.point l
    have m : member j.A x v := by
      unfold member
      rw [eq]
      exact run.live _ ⟨at₀.1,at₀.2.1⟩
    have time := at₀.1.trans_lt (g.strict _ _ (Nat.lt_succ_self _) l)
    have seen := j.stable_bit pay ⟨time,at₁.2.1⟩ e m (run.live _ ⟨at₁.1,at₁.2.1⟩)
    unfold markAt at seen
    rwa [eq] at seen

end Stage
end
end Gacs.Paper.Frontier
