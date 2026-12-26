module

public import Gacs.Paper.S17.PriceAnimation

/-! G → 16.3. Reconstruct an actual chain of repaired members backwards. The distance bound holds for both directions of propagation, including changes of direction. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A receipt path lists the actual physical donor observations.
No monotone-motion or single-attack assumption is made. -/
inductive Path (A : Scene s S D) (a : Time) (o : ℤ) (start : Event) :
    Event → ℕ → Prop
  | root : Path A a o start start 0
  | extend {x u v t n j} (h : Path A a o start ⟨Gap15.near A x j,u⟩ n)
      (view : Column A x a t) (e : Taken A x a t o u v j) :
      Path A a o start ⟨x,t⟩ (n+1)

/-- The old site is at most one pitch farther away for each
horizontal move. All vertical dwells have zero displacement. -/
theorem Path.reach {start stop : Event} (d : Path A a o start stop i) :
    |start.x-stop.x| ≤ (i:ℤ)*s.B := by
  induction d with
  | root => simp
  | @extend x u v t n j h c _ ih =>
    have cost : |Gap15.near A x j-x| = (s.B:ℤ) := by
      unfold Gap15.near
      rw [c.width]
      cases j <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
    change |start.x-Gap15.near A x j| ≤ _ at ih
    change |start.x-x| ≤ _
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (Gap15.near A x j) _).trans (add_le_add ih cost.le)

/-- A real ancestral path with a measured reset budget. It
stops only outside the test strip or on an unbroken column. -/
structure Return (p : Gap15.Fields A) (P : Set ℤ) (a : Time)
    (o x : ℤ) (b : Time) where
  old : Event
  dates : old.t ∈ Set.Icc a b
  mem : belonging A o old.x old.t
  stop : old.x ∈ P → Column.unbroken A old.x a old.t
  length : ℕ
  trace : Path A a o old ⟨x,b⟩ length
  paid : ℕ
  timePaid : a+(paid:Time)*(Gap15.Boundary.clearDelay*s.low) ≤ b
  lengthPaid : length ≤ loadAt p ⟨x,b⟩+paid*healSpan

/-- Add one actual donor edge. If its debit disappeared, the
fresh lifetime pays for up to one entire previous arm. -/
theorem Return.more {P : Set ℤ} {side : Bool} (law : Protocol p)
    (clk : ClearClock p Gap15.Boundary.clearDelay) (c : Column A x a b) (e : Taken A x a b o u v side)
    (old : Return p P a o (Gap15.near A x side) u) :
    Nonempty (Return p P a o x b) := by
  have ut : u ≤ b := le_self_add.trans (e.read.trans e.latest)
  have d : old.old.t ∈ Set.Icc a b := ⟨old.dates.1,old.dates.2.trans ut⟩
  have len := old.lengthPaid
  rcases e.price c law clk with same|spent
  · exact ⟨⟨old.old,d,old.mem,old.stop,old.length+1,.extend old.trace c e,old.paid,
      old.timePaid.trans ut,by rw [same]; omega⟩⟩
  refine ⟨⟨old.old,d,old.mem,old.stop,old.length+1,.extend old.trace c e,
    old.paid+1,?_,?_⟩⟩
  · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left (old.timePaid.trans (le_self_add.trans e.read)) _).trans spent
  have fee := (e.grant.issued (e.kept v ⟨le_rfl,e.latest⟩).2 law.heal).2.2.2.2
  have cap : loadAt p ⟨Gap15.near A x side,u⟩+1 ≤ healSpan := by
    rw [← show loadAt p ⟨x,v⟩ = loadAt p ⟨Gap15.near A x side,u⟩+1 from fee]
    exact load_bound _ _
  rw [add_mul,one_mul]
  omega

end
end Gacs.Paper.Seventeen.Locus
