module

public import Gacs.Paper.S17.StripTests
public import Gacs.Paper.S17.EdgeBlock
public import Gacs.Paper.S17.ShortArm
public import Gacs.Paper.Frontier.Opening

/-! G → F. Link the local paid trace to the actual occupied candidate, using the real lower table on the chosen physical level. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Any tested lower member of an actual §19.5 row has
the correct raw origin. The last producing update legalizes
its address, including when the held letter did not just change. -/
theorem at_stamp (f : Gap15.funded j.s) {i : ℕ}
    (k : i < j.s.Q) (row : cohort j.r j.h y b)
    (dry : deepPast j.s j.L j.h (Nineteen.place j.s y i) b)
    (before : 2*j.s.high ≤ a) (date : a ≤ b) (end' : b ≤ a+reachSpan j.s) :
    Gap15.belonging j.A y (Nineteen.place j.s y i) b := by
  let z := Nineteen.place j.s y i
  have m : (atCell j.A ⟨z,b⟩).kind = .member := (row.2 i k).2
  have live : (atCell j.A ⟨z,b⟩).kind.live := by rw [m]; trivial
  have seen : Gap15.viewed j.A z b := fun _ l g =>
    strip_test (r:=j.r) (c:=j.c) (M:=j.M) (y:=z) rfl rfl rfl dry before end'
      (by simp [z]) (by simp) (date.trans_lt g) l
  have early : j.A.M.P.upper ≤ b := by
    rw [two_mul] at before
    exact le_self_add.trans (before.trans date)
  obtain ⟨_,_,_,act⟩ := Gap15.recent_input j.ground seen live early
  have legal := (j.protocol f).table.place _ _ act live
  have inner := (Twelve.placed z _ legal).1 m
  have res : index (atCell j.A ⟨z,b⟩).toHead = (i:ℤ) := row.1.2 i k
  refine ⟨inner.symm.trans ?_,m⟩
  change z-index (atCell j.A ⟨z,b⟩).toHead*j.s.B = y
  rw [res]
  unfold z Nineteen.place
  ring

/-- A nearby conflicting physical observation forces the
later receipt path to reach outside the earlier body. -/
theorem escapes (f : Gap15.funded j.s) {i : ℕ}
    (k : i < j.s.Q) (left : cohort j.r j.h x v) (right : cohort j.r j.h y b)
    (apart : x ≠ y) (touch : |y-x| < (j.s.next.B:ℤ))
    (dry : deepPast j.s j.L j.h (Nineteen.place j.s y i) b)
    (ready : 2*j.s.high ≤ a) (old : a+j.s.high < v)
    (order : v ≤ b) (duration : b ≤ a+runTime j.s) :
    ∃ w, |w-Nineteen.place j.s y i| ≤ (edgeWidth j.s:ℤ)*j.s.B ∧
      ¬(x ≤ w ∧ w < x+j.s.next.B) := by
  have span := duration.trans (add_le_add_right (short_span j.s) _)
  have m := j.at_stamp f k right dry ready (le_self_add.trans (old.le.trans order)) span
  have checks := strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl j.ground dry ready span
  obtain ⟨w,width,pass⟩ := Locus.outside (j.protocol f) j.clearClock j.orders checks m old order duration
  exact ⟨w,width,fun bad => pass (body_blocks (c:=j.c) j.ok.1.1
    (fun z => (p.present j.n z).mpr) left apart touch bad.1 bad.2)⟩

end Stage

end
end Gacs.Paper.Frontier
