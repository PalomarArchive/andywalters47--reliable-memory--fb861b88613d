module

public import Gacs.Paper.S17.RimClock
public import Gacs.Paper.Gap15.JointSlice

/-! G → F. Obtain all short-slice tests at a disputed pitch, using the true time of a missing address. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus Gap15
variable {i k : ℕ} {dir : Bool}

/-- The longest direct old-stock search used in this
short collar is only 120 pitches. -/
theorem lag120 (s : Level) (l : k ≤ 120) :
    oldLag s k ≤ 63960*s.high := by
  unfold oldLag
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k*533 ≤ 63960 by omega)) zero_le

/-- At most 120 pitches lie in the licensed four percent. -/
theorem rim_inspect (s : Level) (l : k ≤ 120) :
    |(ray s y dir).place k-y| ≤ (k:ℤ)*s.B ∧
      25*|(ray s y dir).place k-y| ≤ (s.next.B:ℤ) := by
  have close : |(ray s y dir).place k-y| ≤ (k:ℤ)*s.B := by
    cases dir <;> simp [Locus.ray,sign]
  exact ⟨close,inspect (by have := reach_modulus s; omega : 25*k ≤ s.Q) close⟩

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o : ℤ}

/-- A true earlier absent pitch is sufficient. There is no
assumption of a prior clock phase, initial colony, or absence
of an old member on the rest of the collar. -/
theorem rim_slices (f : Gap15.funded j.s) (index : i < j.s.Q)
    (test : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (zone : sector j.s o (Nineteen.place j.s o i) dir)
    (late : a+j.s.high < u) (prior : ¬atIndex j.r j.h o i u) :
    Slices j.A o (Nineteen.place j.s o i) dir (u+63960*j.s.high) b := by
  intro z end' early order done span
  have az := ((le_self_add.trans late.le).trans le_self_add).trans early
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground test.dry test.old test.span
  refine ⟨zone,order,span,?_,?_,?_⟩
  · intro k l
    have c := (scan _ (rim_inspect j.s (dir:=dir) l).2).short done
    exact {c with ready := c.ready.trans az, check := fun _ e => c.check _ ⟨az.trans_lt e.1,e.2⟩, other := fun side _ e => c.other side _ ⟨az.trans e.1,e.2⟩}
  · intro k l t h
    exact j.see test (rim_inspect j.s l).2 (az.trans h.1) (h.2.trans done)
  intro k l t h
  dsimp only
  intro base stock
  obtain ⟨n,le,m,r⟩ := approach base index (rim_inspect j.s l).1
  have bound : n ≤ 120 := le.trans l
  have cost : 25*n ≤ j.s.Q := by have := reach_modulus j.s; omega
  have first : u+oldLag j.s n ≤ t :=
    (add_le_add_right (lag120 j.s bound) _).trans (early.trans (le_self_add.trans h.1))
  obtain ⟨live,e⟩ := r.occupies (j.protocol f).table j.orders (realClock j) (actualPurge j) scan
    (fun _ dist _ q => j.see test dist q.1 q.2) test.span cost stock
      (old_delay cost).2 late first (h.2.trans done)
  exact prior (j.already live e)

end Stage

end
end Gacs.Paper.Frontier
