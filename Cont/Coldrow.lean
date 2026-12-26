module

public import Cont.Openor
public import Cont.Notsoon
public import Cont.Youngband

/-! **A row in its growth ages ends soon.** As `not_soon`, for a strip without an end of the stretch: if the middle pitch has not reached the
last Q ages by the date N, no cell is above `growAt` until `earlyN` dates before N. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Ballot Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m n : ℕ}

theorem cold_not_soon (S : j.RimStrip z (date a m) (date a N) (j.s.Q/2)) (room : 400000000 ≤ j.s.plan.R)
    (start : openingAge j.r j.h z (date a m)) (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K)
    (mn : m ≤ n) (long : n+earlyN j ≤ N) {i : ℕ} (iQ : i < j.s.Q) : rowAge j z a i n ≤ growAt j.s := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have big := (period_size C.fund K).1
  have cf := compute_far C.fund K
  have H := highN_pos j
  have eG : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
  have ex : earlyN j = (132*13200000001+2000)*(j.s.Q*highN j.s) := rfl
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ Q3
  have ec (c : ℕ) : date a (m+c*highN j.s) = date a m+(c:Time)*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  have L := lined_of_strip S (r := m+2818*highN j.s) (N := N) (by rw [ec]; norm_num) le_rfl
  have rows : ∀ i, m ≤ i → i ≤ N → whole j z a i := fun i x y => rows_of_strip S (date_le.mpr x) (date_le.mpr y)
  -- all ages of the row at a date in the lined part are high with one
  have spread {q : ℕ} (q1 : m+2818*highN j.s ≤ q) (q2 : q ≤ N) (high : growAt j.s < rowAge j z a i q) (k : ℕ) (kQ : k < j.s.Q) :
      growAt j.s-j.s.Q < rowAge j z a k q := by
    have low := L.2 q q1 q2
    have w := rows q (by omega) q2
    rcases le_total k i with q|q
    · have := w.spread low i iQ (i-k) (by omega)
      rw [show (i:ℤ)-((i-k:ℕ):ℤ) = k by omega] at this
      omega
    · have := w.spread_up low i (k-i) (by omega)
      rw [show (i:ℤ)+((k-i:ℕ):ℤ) = k by omega] at this
      omega
  by_contra! high
  rcases Nat.lt_or_ge n (m+2*highN j.s) with c₀|c₀
  · have ages := two_dwells C (m := m) (by omega) (fun w hw => S.rows w ⟨hw.1,hw.2.trans (date_le.mpr (by omega))⟩) (B := j.s.plan.R*j.s.Q/264)
      (by have := opening_rate start; omega) (by have := rate_process j.s; have := Ballot.margin j.s room; omega)
    have := ages (date a n) ⟨date_le.mpr mn,date_le.mpr c₀.le⟩ i iQ
    have us := period_long C.fund K
    change growAt j.s < (stateRow j.r j.h z (date a n) i).age.val at high
    omega
  rcases Nat.lt_or_ge n (m+2820*highN j.s) with c|c
  · have top : m ≤ n := by omega
    have b : Hearing j z (date a m) (date a n) (j.s.Q/2) := by
      have rn := (S.rows (date a n) ⟨date_le.mpr top,date_le.mpr (by omega)⟩).2.1
      refine ⟨⟨S.fund,S.inside,fun y loc v lo hi => S.dry y loc v lo (hi.trans (date_le.mpr (by omega))),fun i on v pos => S.safe i on v ⟨pos.1,pos.2.trans (date_le.mpr (by omega))⟩,
        fun v hit early => S.warm v ⟨hit.1,hit.2.trans (date_le.mpr (by omega))⟩ early,fun w hw => S.low w ⟨hw.1,hw.2.trans_le (date_le.mpr (by omega))⟩⟩,room,start,?_,fun k kQ => ?_⟩
      · have := ec 1
        rw [Nat.cast_one,one_mul,one_mul] at this
        rw [← this]
        exact date_le.mpr (by omega)
      · have dist := pitch_distance (s:=j.s) (n:=j.s.Q) rn kQ i iQ (by omega) (by omega)
        change growAt j.s < (stateRow j.r j.h z (date a n) i).age.val at high
        change j.s.compute+1 ≤ (stateRow j.r j.h z (date a n) k).age.val
        omega
    have dr := b.drift (k := 2820) iQ le_rfl (date_le.mpr top) le_rfl (by rw [← ec]; exact date_le.mpr c.le)
    have sm := b.small iQ
    have st := (stages j.s).2
    change growAt j.s < heightAt j z i (date a n) at high
    omega
  obtain ⟨r',hr⟩ : ∃ r', r' = m+2819*highN j.s := ⟨_,rfl⟩
  obtain ⟨m',rfl⟩ : ∃ m', n = r'+m' := ⟨n-r',by omega⟩
  obtain ⟨N',hN⟩ : ∃ N', N = r'+N' := ⟨N-r',by omega⟩
  have W : Window j z (a+r') N' := by
    have := window_of_rows C (r := r') (by omega) (by omega) (fun i x y => rows i (by omega) y)
    rwa [show N-r' = N' by omega] at this
  have es (k : ℤ) (i : ℕ) : rowAge j z (a+r') k i = rowAge j z a k (r'+i) := by unfold rowAge; rw [date_shift]
  have L' := lined_of_strip S (a := a+r') (r := m') (N := N') (by rw [date_shift]; refine le_trans (le_of_eq ?_) (date_le.mpr (show m+2818*highN j.s ≤ r'+m' by omega)); rw [ec]; norm_num)
    (by rw [date_shift,← hN])
  have fin := W.row_climbs_from (g := growAt j.s-j.s.Q) (G := 13200000001) L'.1 (by omega) (by omega) (by omega) (by omega)
    (by rw [show stopAt j.s = j.s.U-10200000000*j.s.Q from rfl]; omega) big (fun b k kQ => site_trunc (A.shift (r := r') (by omega) b k kQ) (by omega))
    (fun k kQ => by rw [es]; exact spread (by omega) (by omega) high k kQ) (k := 0) (n := N') (by omega) (by omega) le_rfl
  have := L'.2 N' (by omega) le_rfl 0 le_rfl (by omega)
  rw [Nat.cast_zero] at fin
  omega

end
end Gacs.Paper.SteadyBirth
