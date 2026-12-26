module

public import Cont.Sides

/-! **From a date without support to a bare row.** For a strip of dates a, a+1, …, a+N of the base z.
(a) A row which is whole and passes its damage test on one upper dwell of dates has a candidate there, so it is supported.
    Hence before a date q without support the row is not whole throughout any such window inside the lookback of q.
(b), (c) On a strip which begins after q the strip theorem `Clean.settles` applies as it stands. Its outcome, with (a):
    BARE from an explicit date to the end of the strip; or HEALED: whole again for a window, and then it has a candidate
    and is supported again (the member rule can complete a broken row without any conversion, so this is NOT excluded);
    or CONVERTED: a conversion to z inside the strip, so after q.
IMPORTS. `Mine.Body`, `Mine.Cluster` and `Mine.Strip` each pass the memory limit of the check by themselves today (15.2 to
15.3 GB mapped, through `Frontier.DuetArmDonor`). So this file imports `Mine.Sides` only, and
- `whole j z a n` is written out as `∀ i, 0 ≤ i → i < Q-1 → touch j z a n i`, `bare j z t` as `∀ i, ¬claim j z i t`;
- `Doom.supportedAt j z q` is written out as `supported j z q`; all three are the same propositions by definition;
- the guards of `Clean` are the hypothesis `tests`, which is `fun v l h => (C.tests 0 _ _ v l h).2`;
- the outcome of `Clean.settles` is the hypothesis `settles` of `strip_ends`, with `Hot := hot j z a`, `K := highN+seekN`,
  `b := burst j`. The instance with `Clean.settles` itself is NOT compiled here.
The damage test `unhurt` of the dates is a hypothesis: `Clean` holds guards and tested reads, not the absence of lower
damage for the 5.6·10⁷ dwells which `unhurt` asks. `unhurt_of_dry` gives it from a damage free direct strip. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

/-- `Doom.supportedAt j z q`, written out: some candidate of the base z lies in the lookback of q. -/
def supported (j : Stage p d) (z : ℤ) (q : Time) : Prop :=
  ∃ w, w ≤ q ∧ q < w+Nineteen.lookback j.s ∧ candidate j.r j.h z w

variable {j : Stage p d} {z : ℤ} {a N n n₁ n₂ S K b : ℕ} {q lo hi H : Time}

/-- The damage test of a date, from a direct strip without lower damage. -/
theorem unhurt_of_dry {v : Time} (dry : ∀ y ∈ Ten.I j.s.next.B z false, ∀ t, lo < t → t ≤ hi → j.h y t ∉ j.L.L.bad)
    (early : lo+Fifteen.splitT Fifteen.paidIsland j.s.high ≤ v) (late : v+3*j.s.high ≤ hi) :
    unhurt j.s j.L j.h z v :=
  fun y hy t l r => dry y hy t (lt_of_add_lt_add_right (early.trans_lt r)) (l.trans late)

/-- A whole row is a cohort (`whole.cohort` of `Body`, repeated for the import). -/
theorem cohort_of_whole (h : ∀ i : ℤ, 0 ≤ i → i < (j.s.Q:ℤ)-1 → touch j z a n i) :
    Nineteen.cohort j.r j.h z (date a n) := by
  have two : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega
  have on (i : ℕ) (l : i < j.s.Q) : claim j z i (date a n) := by
    rcases Nat.lt_or_ge (i+1) j.s.Q with q|q
    · exact (h i (by omega) (by omega)).1
    · have := (h ((i:ℤ)-1) (by omega) (by omega)).2.1
      rwa [show (i:ℤ)-1+1 = i by ring] at this
  have live (i : ℕ) (l : i < j.s.Q) : (stateRow j.r j.h z (date a n) i).kind.live := by
    rw [show (stateRow j.r j.h z (date a n) i).kind = .member from (on i l).1]; trivial
  refine ⟨⟨⟨live,fun i (l : i+1 < j.s.Q) => ?_⟩,fun i (l : i < j.s.Q) => ?_⟩,
    fun i l => ⟨(j.ground.letters _ (live i l)).1,(on i l).1⟩⟩
  · have c := (h i (by omega) (by omega)).2.2
    change siblings (atCell j.A ⟨pt j z i,_⟩) (atCell j.A ⟨Gap15.near j.A (pt j z i) true,_⟩) true at c
    rw [near_right] at c
    change siblings (atCell j.A ⟨pt j z i,_⟩) (atCell j.A ⟨pt j z ((i+1:ℕ):ℤ),_⟩) true
    rw [show (((i+1:ℕ):ℤ)) = (i:ℤ)+1 by push_cast; ring]
    exact c
  · change (stateRow j.r j.h z (date a n) i).addr.val%(j.s.Q:ℤ) = i
    rw [show (stateRow j.r j.h z (date a n) i).addr.val = (i:ℤ) from (on i l).2]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **(a) A whole row of one upper dwell has a candidate.** Its first cell is occupied and guarded for one upper dwell, so
it switches there (`Fourteen.last_switch`); the row is a cohort at that date. -/
theorem whole_candidate (n₂N : n₂ ≤ N) (len : n₁+highN j.s ≤ n₂)
    (tests : ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N → guard j.A.M j.A.h (pt j z 0) v true)
    (all : ∀ m, n₁ ≤ m → m ≤ n₂ → ∀ i : ℤ, 0 ≤ i → i < (j.s.Q:ℤ)-1 → touch j z a m i)
    (sound : ∀ i, n₁ ≤ i → i ≤ n₂ → unhurt j.s j.L j.h z (date a i)) :
    ∃ i, n₁ ≤ i ∧ i ≤ n₂ ∧ candidate j.r j.h z (date a i) := by
  have Q : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega
  have Q0 : 0 < j.s.Q := by omega
  have Hd : date a n₁+j.s.high ≤ date a n₂ := by
    rw [← high_cast,← date_add]
    exact date_le.mpr len
  have occ : ∀ u, date a n₁ ≤ u → u ≤ date a n₂ → j.L.L.present (j.h (Nineteen.place j.s z 0) u) := by
    intro u l h
    obtain ⟨i,i1,i2,_,s⟩ := grid_of (j := j) l h
    have e : j.h (Nineteen.place j.s z 0) u = j.h (Nineteen.place j.s z 0) (date a i) := s _
    rw [e]
    exact ((cohort_of_whole (all i i1 i2)).2 0 Q0).1
  have up : Fourteen.up j.M j.h (Nineteen.place j.s z 0) (date a n₂) :=
    fun u l h => occ u (le_of_add_le_add_right (Hd.trans h)) l
  have obs : Fourteen.observed j.M j.h (Nineteen.place j.s z 0) (date a n₂) := by
    intro v l h
    have lo : date a n₁ ≤ v := (lt_of_add_lt_add_right (Hd.trans_lt h)).le
    have g := tests v (((date_le.mpr (Nat.zero_le _)).trans lo).trans le_self_add) (l.trans (date_le.mpr n₂N))
    have e : pt j z 0 = Nineteen.place j.s z 0 := by unfold pt Nineteen.place; push_cast; rfl
    rw [e] at g
    exact g
  obtain ⟨v,vt,near,sw⟩ := Fourteen.last_switch j.ground.tests up obs (le_add_self.trans Hd)
  obtain ⟨c,rfl⟩ := switches_integer j.gridline sw
  have l1 : a+n₁ ≤ c := by
    have := lt_of_add_lt_add_right (Hd.trans_lt near)
    unfold date at this
    exact_mod_cast this.le
  have l2 : c ≤ a+n₂ := by
    unfold date at vt
    exact_mod_cast vt
  have e : date a (c-a) = (c:Time) := by
    unfold date
    rw [show a+(c-a) = c by omega]
  have g1 : n₁ ≤ c-a := by omega
  have g2 : c-a ≤ n₂ := by omega
  refine ⟨c-a,g1,g2,?_⟩
  rw [e]
  exact ⟨⟨0,Q0,sw⟩,e ▸ sound (c-a) g1 g2,e ▸ cohort_of_whole (all (c-a) g1 g2)⟩

end
end Gacs.Paper.SteadyBirth
