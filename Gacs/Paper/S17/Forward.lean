module

public import Gacs.Paper.S17.Recoil

/-! 17.2 → Crossing.clock. A tip which remains a Member
throughout a missing-address test cannot be marked or
exhausted. Obtain the next physical write, including the
possibility that the currently held state was read earlier. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (ClearClock Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {i : ℕ}
    {a t b d : Time} {f : Gap15.Fields A} {q : ℕ} {w : Purging A}

namespace MemberRun
variable (r : MemberRun A x a t)
include r

/-- Within one upper period the next switch has read
the letter actually held at b. It may have read it before b. -/
theorem next_write (l : a+A.M.P.upper ≤ b) (h : b+A.M.P.upper ≤ t) :
    ∃ v, b < v ∧ v ≤ b+A.M.P.upper ∧ switch A.h x v ∧
      ∃ i, a ≤ i ∧ i ≤ v ∧ A.h x i = A.h x b ∧ Gap15.producedAt A x i v := by
  have q : up A.M A.h x (b+A.M.P.upper) := fun _ u g =>
    r.run.occupied _ (le_self_add.trans (l.trans (le_of_add_le_add_right g))) (u.trans h)
  have g : observed A.M A.h x (b+A.M.P.upper) := fun _ u d =>
    r.tests _ ⟨le_self_add.trans (l.trans (le_of_add_le_add_right d.le)),u.trans h⟩
  obtain ⟨y,p,m,o⟩ := last_switch r.ground.tests q g le_add_self
  let U := {v | b < v ∧ v ≤ b+A.M.P.upper ∧ switch A.h x v}
  have finite : U.Finite := (r.ground.regular.finite x (b+A.M.P.upper)).subset
    (fun _ k => ⟨k.2.1,k.2.2⟩)
  have ne : finite.toFinset.Nonempty := ⟨y,finite.mem_toFinset.mpr
    ⟨lt_of_add_lt_add_right m,p,o⟩⟩
  let v := finite.toFinset.min' ne
  have picked : v ∈ U := finite.mem_toFinset.mp (Finset.min'_mem _ ne)
  obtain ⟨u,sw,k,_⟩ := prior r.ground.regular.finite (zero_le.trans_lt picked.1) picked.2.2
  have done : u ≤ b := by
    by_contra! later
    exact k.1.not_ge (Finset.min'_le _ _ (finite.mem_toFinset.mpr
      ⟨later,k.1.le.trans picked.2.1,sw⟩))
  have fixed := throughout r.ground.regular.right k done picked.1
  have present : A.M.L.present (A.h x u) := by
    rw [←fixed]
    exact r.run.occupied _ (le_self_add.trans l) (le_self_add.trans h)
  obtain ⟨i,_,lag,short,eq,f₀⟩ := observation r.run.passed r.run.regular r.run.finite sw k
    present (r.tests _ ⟨le_self_add.trans (l.trans picked.1.le),picked.2.1.trans h⟩)
  exact ⟨v,picked.1,picked.2.1,picked.2.2,i,
    le_of_add_le_add_right ((l.trans picked.1.le).trans short.le),
    le_self_add.trans lag,eq.trans fixed.symm,f₀⟩

end MemberRun

end
end Gacs.Paper.Seventeen

