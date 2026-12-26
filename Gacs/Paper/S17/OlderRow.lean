module

public import Gacs.Paper.S17.ArmExtent

/-! G → the two-date conflict at a clean body. Rule out an ancestral step straddling an occupied earlier observation, using the actual latent input. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A site cannot carry the given origin at the old date,
nor a dormant letter during an incoming member write. -/
def barrier (A : Scene s S D) (o x : ℤ) (v : Time) :=
  (atCell A ⟨x,v⟩).kind ≠ .latent ∧
  ∀ t, belonging A o x t →
    ¬presentResidue A x v (index (atCell A ⟨x,t⟩).toHead)

/-- A continuous active suffix at a blocked column starts
strictly later than the conflicting observed row. Its donor
was already sampled strictly later than that row. -/
theorem Taken.after {d : Bool} {z : Time} (k : Taken A x a b o u v d)
    (guard : barrier A o x z) (law : Protocol p) (past : z ≤ b) : z < u := by
  by_contra! e
  rcases lt_or_ge z v with before|later
  · have first := k.kept _ ⟨le_rfl,k.latest⟩
    have dormant := (k.grant.issued first.2 law.heal).1
    apply guard.1
    change (A.F (A.h x z)).kind = _
    rw [k.grant.2.2.2 _ ⟨e,before⟩]
    exact dormant
  have last := k.kept z ⟨later,past⟩
  exact guard.2 z last ⟨by rw [last.2]; trivial,rfl⟩

/-- A whole return cannot stay on blocked sites. Every link
uses a real read after the older row until the first free site. -/
theorem Path.older {start stop : Event} (d : Path A a o start stop i)
    (law : Protocol p) (guard : ∀ y, |y-stop.x| ≤ (i:ℤ)*s.B → barrier A o y v)
    (old : v ≤ stop.t) : v ≤ start.t := by
  induction d with
  | root => exact old
  | @extend x u w t n j h c e ih =>
    have paid : |Gap15.near A x j-x| = (s.B:ℤ) := by
      unfold Gap15.near
      rw [c.width]
      cases j <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
    have late := e.after (guard x (by simp)) law old
    refine ih ?_ late.le
    intro y close
    change |y-Gap15.near A x j| ≤ (n:ℤ)*s.B at close
    apply guard
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le y _ x).trans (add_le_add close paid.le)

/-- Hence a sufficiently old actual barrier forces the
measured ancestry outside its blocked region. -/
theorem Return.reaches {P : Set ℤ} (d : Return p P a o x b)
    (law : Protocol p) (scan : ∀ y ∈ P, Column A y a b)
    (atRoot : d.old.x ∈ P)
    (late : a+A.M.P.upper < v) (old : v ≤ b) :
    ∃ y, |y-x| ≤ (d.length:ℤ)*s.B ∧ ¬barrier A o y v := by
  by_contra! deny
  have p₀ := d.trace.older law deny old
  have bad := deny _ d.trace.reach
  have c := (scan _ atRoot).short d.dates.2
  apply bad.2 _ d.mem
  exact c.preserved law.table (d.stop atRoot) late p₀ le_rfl
    ⟨by rw [d.mem.2]; trivial,rfl⟩

end
end Gacs.Paper.Seventeen.Locus
