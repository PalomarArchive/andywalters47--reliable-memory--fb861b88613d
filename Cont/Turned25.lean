module

public import Cont.Turned24

/-! **What `Spry` follows from** (the part `expired` of `Calm`, for the arm cells of the row).

`expired` holds for a cell which is `late` (live, not a member, above `compute` and `stopAt`, in its last 12000 Q ages) and
whose residence count stands at 100 U. A change at a read whose centre is not late writes a count of at most 38 (`reset_call`); a change
at a late centre adds one; the changes of a live cell are a lower dwell apart (`Watched.lingers`). So an arm cell expires only
if it is late over more than 100 U - 2 lower dwells without a break, or if its count was high at the first date.

* `reset_call`: the one-call fact. NOTE for the next machine version: like `residence_step` (`Mine.Turned15`) it unfolds
  `D.nextResidence` through `assembled`; it is used only for a cell which is still an arm cell after the call.
* `Watched.reset`: a live cell which was not late at date m is not late at date n, or its count was at most 38 at a date after m.
* `Watched.reset_unexpired`: no expiry within T lower dwells of a date at which the cell was not late (T + 38 < 100 U).
* `Clean.spry`: `Spry` from `rest` (the count of each row cell at date 0 is more than T+1 below 100 U) and `brisk` (an arm
  cell of the row at a date n > T lowN was not late at some date of the last T lowN). Both speak of cells INSIDE the row.
  `brisk` is a rate for the last ages of the arm; it is not proved (the record `Turn` has no such rate). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A change at a read whose centre is not late leaves a residence count of at most 38 (a member keeps a seat count up to 38). -/
theorem reset_call {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s} (call : Follows w d)
    (live : d.kind.live) (early : ¬w.center.2.late) : d.residence.val ≤ 38 := by
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [put_residence]
  change (if (change w).kind = .member then addSeat w else w.center.2.nextResidence).val ≤ 38
  unfold addSeat D.nextResidence
  rw [ite_eq_right early]
  split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m T i : ℕ} {D : Bool}

/-- A live cell which was not late at date m is not late at date n, or its count was at most 38 at a date in between. -/
theorem Watched.reset (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m ≤ n) (nN : n ≤ N)
    (lv : ∀ q, m ≤ q → q ≤ n → liveAt j z k (date a q)) (early : ¬(j.cell (j.A.h (pt j z k) (date a m))).2.late) :
    ¬(j.cell (j.A.h (pt j z k) (date a n))).2.late ∨ ∃ c, m < c ∧ c ≤ n ∧ tRes j z a k c ≤ 38 := by
  induction n, mn using Nat.le_induction with
  | base => exact .inl early
  | succ n mn ih =>
    have old := ih (by omega) (fun q x y => lv q x (by omega))
    by_cases st : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · rw [st]
      exact old.imp id fun ⟨c,h1,h2,h3⟩ => ⟨c,h1,by omega,h3⟩
    rcases old with e|⟨c,h1,h2,h3⟩
    · have l1 := lv (n+1) (by omega) le_rfl
      obtain ⟨u,r,same⟩ := W.follows k0 kQ (by omega : n+1 ≤ N) st l1
      have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (n+1)))).2 :=
        j.physical (atTime j.A.h u) _ _ r.called
      have e' : ¬(j.readControl (pt j z k) u).center.2.late := by
        change ¬(j.cell (j.A.h (pt j z k) u)).2.late
        rw [same]
        exact e
      exact .inr ⟨n+1,by omega,le_rfl,reset_call f l1 e'⟩
    · exact .inr ⟨c,h1,by omega,h3⟩

/-- **No expiry within T lower dwells of a date at which the cell was not late.** -/
theorem Watched.reset_unexpired (W : Watched j z a N) (S : Site j (pt j z k) a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (mn : m ≤ n) (nN : n ≤ N) (lv : ∀ q, m ≤ q → q ≤ n → liveAt j z k (date a q))
    (early : ¬(j.cell (j.A.h (pt j z k) (date a m))).2.late) (near : n ≤ m+T*lowN j.s) (TU : T+38 < 100*j.s.U) :
    ¬(j.readControl (pt j z k) (date a n)).center.2.expired := by
  intro ex
  rcases W.reset k0 kQ mn nN lv early with e|⟨c,h1,h2,h3⟩
  · exact e ex.1
  · obtain ⟨K,le,far⟩ := W.lingers S k0 kQ h2 nN (fun q x y => lv q (by omega) y)
    have small : K ≤ T := by
      by_contra big
      have := Nat.mul_le_mul_right (lowN j.s) (show T+1 ≤ K by omega)
      rw [Nat.add_mul] at this
      omega
    have top : tRes j z a k n = 100*j.s.U := ex.2
    omega

end
end Gacs.Paper.SteadyBirth
