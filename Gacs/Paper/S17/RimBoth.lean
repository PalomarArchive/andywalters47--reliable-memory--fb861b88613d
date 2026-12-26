module

public import Gacs.Paper.S17.RimEntry

/-! G → F. One unavoidable missed pitch makes both sets of upper collar tests available in a common interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus Gap15
variable {i k : ℕ} {dir way : Bool}

/-- Forget the earlier part of a collection of subintervals. -/
theorem rim_later {S D : Type} {A : Scene s S D} {o : ℤ}
    (g : Slices A o y dir a b) (l : a ≤ t) : Slices A o y dir t b :=
  fun d m n c => g (l.trans d) m n c

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o q : ℤ}

/-- For a member of the correct physical origin in this
strip, the lower residue and occupancy tests hold directly. -/
theorem rim_here (zone : sector j.s o (Nineteen.place j.s o i) dir)
    (act : belonging j.A o (Nineteen.place j.s o i) t) :
    atIndex j.r j.h o i t := by
  have e := zone.inner (A:=j.A) (i:=0) (t:=t) (by decide)
    (by rw [ray_zero]; exact act)
  rw [ray_zero] at e
  have live : (atCell j.A ⟨Nineteen.place j.s o i,t⟩).kind.live := by rw [act.2]; trivial
  refine j.already live ?_
  unfold Twelve.colony index
  unfold addrAt at e
  rw [Int.emod_eq_of_lt e.1.1 e.1.2]
  exact act.1

/-- Start with the side whose aligned coordinate was absent.
A later member on it forces a second miss across the seam.
The second old-stock wait ends at most 4,000,127,922 upper
dwells after the common search start. -/
theorem rim_both (f : Gap15.funded j.s) (ii : i < j.s.Q) (kk : k < j.s.Q)
    (xside : sector j.s o (Nineteen.place j.s o i) dir)
    (yside : sector j.s q (Nineteen.place j.s q k) way)
    (diff : o ≠ q)
    (near : |Nineteen.place j.s o i-Nineteen.place j.s q k| < (j.s.B:ℤ))
    (left : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (right : Search j.s j.L j.h (Nineteen.place j.s q k) a v)
    (time : a+15000127922*j.s.high ≤ b)
    (act : belonging j.A o (Nineteen.place j.s o i) b)
    (miss : ¬atIndex j.r j.h o i (startRim j.s a)) :
    Slices j.A o (Nineteen.place j.s o i) dir (a+4000127922*j.s.high) b ∧
    Slices j.A q (Nineteen.place j.s q k) way (a+4000127922*j.s.high) v := by
  have run : Slices j.A o (Nineteen.place j.s o i) dir (startRim j.s a+63960*j.s.high) b :=
    j.rim_slices f ii left xside (warmRim _ _).1 miss
  let r := startRim j.s a+63960*j.s.high
  have early : r+4000000000*j.s.high+63960*j.s.high = a+4000127922*j.s.high := by
    unfold r startRim
    ring
  have length : r+4000000000*j.s.high ≤ b := by
    refine le_self_add.trans (early.le.trans ?_)
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans time
  obtain ⟨z,latest,bound,seen⟩ := run.earlier (j.slice_bound f) act le_rfl length
  have later := (warmRim j.s a).1.trans (le_self_add.trans_lt latest)
  have void := clash j.ok.1.1 diff near (j.rim_here xside seen)
  have both : Slices j.A q (Nineteen.place j.s q k) way (z+63960*j.s.high) v :=
    j.rim_slices f kk right yside later void
  exact ⟨rim_later run ((latest.le.trans bound).trans (le_self_add.trans early.le)),
    rim_later both ((add_le_add_left bound _).trans early.le)⟩

end Stage

end
end Gacs.Paper.Frontier
