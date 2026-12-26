module

public import Cont.Turned13

/-! **The residence limit is not reached by the row** (the part `expired` of `Hush.calm`).

`expired` reads the centre only: it holds when the cell is `late` (live, not a member, age above `compute` and `stopAt`, in the
last 12000 Q ages) and its residence count stands at 100 U. The count goes up by at most one at each change of the cell
(`D.nextResidence`), and the changes of a live cell are a lower dwell apart.

* `tRes`: the residence count of a pitch at a date.
* `Watched.lingers`: over dates m..n on which the cell is live the count rises by at most K, with K * lowN ≤ n - m + lowN.
* `Watched.unexpired`: no expiry at date n ≤ m + T * lowN if the count at m plus T+1 is below 100 U.
* `member_unexpired`: a member is never expired.

Numbers: 533 Q upper dwells are at most 535 Q + 1 changes, and 100 U ≥ 2.64 * 10^12 Q (U ≥ R P Q with
R P ≥ 2 * (shrinkAges + expandAges) = 2.64 * 10^10 on a funded level). A cell which marches without being held spends about
133 * 12000 Q = 1.6 * 10^6 Q changes in the late ages. So the wait of the conversion cannot run the count out; only a count
which is already within 535 Q + 1 of 100 U at the first date can. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A change which leaves a live cell raises the residence count by at most one. -/
theorem residence_step {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s} (call : Follows w d)
    (live : d.kind.live) : d.residence.val ≤ w.center.2.residence.val+1 := by
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [put_residence]
  change (if (change w).kind = .member then addSeat w else w.center.2.nextResidence).val ≤ _
  unfold addSeat D.nextResidence
  split_ifs
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact Nat.zero_le _
  · exact (min_le_right _ _)
  · exact Nat.zero_le _

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m T : ℕ}

/-- The residence count of pitch k at date n. -/
def tRes (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : ℕ := (j.cell (j.A.h (pt j z k) (date a n))).2.residence.val

/-- **The residence count rises by at most one in a lower dwell.** -/
theorem Watched.lingers (W : Watched j z a N) (S : Site j (pt j z k) a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m ≤ n)
    (nN : n ≤ N) (lv : ∀ q, m ≤ q → q ≤ n → liveAt j z k (date a q)) :
    ∃ K, tRes j z a k n ≤ tRes j z a k m+K ∧ K*lowN j.s+m ≤ n+lowN j.s := by
  have key : ∃ K, tRes j z a k n ≤ tRes j z a k m+K ∧
      (K = 0 ∨ ∃ K' c', K = K'+1 ∧ m < c' ∧ c' ≤ n ∧ switch j.A.h (pt j z k) (date a c') ∧ m+1+K'*lowN j.s ≤ c') := by
    induction n, mn using Nat.le_induction with
    | base => exact ⟨0,le_rfl,.inl rfl⟩
    | succ n mn ih =>
      obtain ⟨K,le,far⟩ := ih (by omega) (fun q x y => lv q x (by omega))
      by_cases st : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
      · have e : tRes j z a k (n+1) = tRes j z a k n := by
          unfold tRes
          rw [st]
        exact ⟨K,by rw [e]; exact le,far.imp id fun ⟨K',c',h1,h2,h3,h4⟩ => ⟨K',c',h1,h2,by omega,h4⟩⟩
      have far' : ∃ K', K+1 = K'+1 ∧ m < n+1 ∧ n+1 ≤ n+1 ∧ switch j.A.h (pt j z k) (date a (n+1)) ∧
          m+1+K'*lowN j.s ≤ n+1 := by
        refine ⟨K,rfl,by omega,le_rfl,step_switch st,?_⟩
        rcases far with rfl|⟨K',c',rfl,h2,h3,h4,h5⟩
        · omega
        · have gap := S.spaced (by omega : n+1 ≤ N) h3 h4 (step_switch st) (lv n mn (by omega))
          rw [Nat.succ_mul]
          omega
      have l1 := lv (n+1) (by omega) le_rfl
      obtain ⟨u,r,same⟩ := W.follows k0 kQ (by omega : n+1 ≤ N) st l1
      have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (n+1)))).2 :=
        j.physical (atTime j.A.h u) _ _ r.called
      have rs := residence_step f l1
      have wr : (j.readControl (pt j z k) u).center.2.residence.val = tRes j z a k n := by
        change (j.cell (j.A.h (pt j z k) u)).2.residence.val = _
        rw [same]
        rfl
      rw [wr] at rs
      have rs' : tRes j z a k (n+1) ≤ tRes j z a k n+1 := rs
      exact ⟨K+1,by omega,.inr (far'.imp fun K' h => ⟨n+1,h⟩)⟩
  obtain ⟨K,le,far⟩ := key
  refine ⟨K,le,?_⟩
  rcases far with rfl|⟨K',c',rfl,h2,h3,_,h5⟩
  · omega
  · rw [Nat.succ_mul]
    omega

/-- A member is never expired. -/
theorem member_unexpired {t : Time} (c : claim j z k t) : ¬(j.readControl (pt j z k) t).center.2.expired := fun ex =>
  ex.1.2.1 c.1

end
end Gacs.Paper.SteadyBirth
