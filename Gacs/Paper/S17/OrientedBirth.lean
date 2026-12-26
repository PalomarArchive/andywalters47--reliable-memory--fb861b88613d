module

public import Gacs.Paper.S17.ThroughHold
public import Gacs.Paper.S17.PriceAnimation

/-! G → F. An actual 14.20 animation, using one fixed witnessing read if a physical call admits several. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Use the very same physical read when a granted life is
inspected at two later dates. -/
def issuedOn (A : Scene s S D) (x : ℤ) (a : Time) (o : ℤ)
    (j : Bool) (v : Time) : Time :=
  if h : ∃ u, Taken A x a v o u v j then h.choose else 0

namespace Taken
variable (l : Taken A x a b o u v j)
include l

/-- A receipt can be seen on any prefix after its activation. -/
theorem earlier (fromV : v ≤ t) (toB : t ≤ b) : Taken A x a t o u v j :=
  ⟨l.first,l.read,fromV,l.early,l.change,l.grant,
    fun _ h => l.kept _ ⟨h.1,h.2.trans toB⟩⟩

/-- The selected read is itself a valid witness. This convention
makes no uniqueness assumption about a production interval. -/
theorem fixed : Taken A x a b o (issuedOn A x a o j v) v j := by
  have e : ∃ w, Taken A x a v o w v j := ⟨u,l.earlier le_rfl l.latest⟩
  rw [issuedOn,dite_eq_left e]
  exact {e.choose_spec with latest := l.latest, kept := l.kept}

/-- Strictly earlier than the installation even in continuous
time, since the read costs at least a quarter lower dwell. -/
theorem prior : u < v :=
  (lt_add_of_pos_right u (div_pos (limits s).2.2.1 (by norm_num))).trans_le l.read

/-- The selected earlier letter on the child is dormant all
the way up to its installation. -/
theorem idle (d : Protocol p) (h : t ∈ Set.Ico u v) :
    (atCell A ⟨x,t⟩).kind = .latent := by
  have k := (l.grant.issued (l.kept v ⟨le_rfl,l.latest⟩).2 d.heal).1
  change (A.F (A.h x t)).kind = _
  rwa [l.grant.2.2.2 t h]

/-- A later sample uses an installation no earlier than the
one at the earlier sample, and a strictly later installation
reads after the earlier activation. -/
theorem ordered (d : Protocol p) {t' u' v' : Time}
    (e : Taken A x a t' o u' v' j) (h : b ≤ t') : v = v' ∨ v ≤ u' := by
  rcases lt_trichotomy v v' with r|r|r
  · refine .inr (le_of_not_gt fun earlier => ?_)
    have eq := (l.kept v ⟨le_rfl,l.latest⟩).2
    rw [e.idle d ⟨earlier.le,r⟩] at eq
    contradiction
  · exact .inl r
  obtain ⟨w,hc,ht⟩ := exists_between (max_lt r l.prior)
  have eq := (e.kept w ⟨(le_max_left _ _).trans hc.le,ht.le.trans (l.latest.trans h)⟩).2
  rw [l.idle d ⟨(le_max_right _ _).trans hc.le,ht⟩] at eq
  contradiction

end Taken

end
end Gacs.Paper.Seventeen.Locus
