module

public import Cont.Phantom2
public import Cont.Marked
public import Gacs.Paper.Gap15.ClockMarkPrior

/-! **The retired row of a stretch is fresh, and how it ends.** At the end hi of a stretch whose row is doomed, the row is
`Fresh` (all Q members under the late order, none frozen, the center oldest and just arrived in the last Q ages). With
`Marked`: on a strip around hi the retired row ends BARE, or CONVERTED, or STUCK. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section fresh
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {lo hi : Time} {a m : ℕ}

/-- **The doomed row at the end of its stretch is fresh.** The end hi is the date a+m+1. -/
theorem fresh_of_stretch (b : Stretch j z lo hi (j.s.Q/2)) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (doom : Doom.agreed j z hi) (e : date a (m+1) = hi) : Fresh j z a (m+1) := by
  have Q := (stages j.s).1
  have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have H1 : (1:Time) ≤ j.s.high := by
    rw [← high_cast]
    exact_mod_cast (low_pos j.s).trans_le (low_high j.s)
  have L : (2819:Time) ≤ (lead j.s:Time) := by exact_mod_cast (show 2819 ≤ lead j.s by unfold lead; omega)
  have step : date a m+1 = hi := by rw [← e,date_add]; norm_num
  have far : lo+2817*j.s.high+2 ≤ hi := calc
    lo+2817*j.s.high+2 ≤ lo+2817*j.s.high+2*j.s.high := by
      gcongr
      calc (2:Time) = 2*1 := by ring
        _ ≤ 2*j.s.high := by gcongr
    _ = lo+2819*j.s.high := by ring
    _ ≤ lo+(lead j.s:Time)*j.s.high := by gcongr
    _ ≤ hi := paid
  have mat0 : lo+2817*j.s.high < date a m := by
    rw [← step] at far
    have : lo+2817*j.s.high+1+1 ≤ date a m+1 := by rwa [add_assoc,one_add_one_eq_two]
    exact lt_of_lt_of_le (lt_add_one _) (le_of_add_le_add_right this)
  have mat1 : lo+2817*j.s.high < hi := mat0.trans_le (le_self_add.trans step.le)
  have in0 : date a m ∈ Set.Icc lo hi := ⟨(le_self_add.trans mat0.le),le_self_add.trans step.le⟩
  have in1 : hi ∈ Set.Icc lo hi := ⟨le_self_add.trans mat1.le,le_rfl⟩
  have r0 := b.strip.rows _ in0
  have r1 := b.strip.rows _ in1
  have cold (v : Time) (hv : v ∈ Set.Icc lo hi) (late : lo+2817*j.s.high < v) (n : ℕ) (on : n < j.s.Q) :
      (stateRow j.r j.h z v n).frozen.val = 0 :=
    j.thawed_rim b.strip.dry b.strip.safe (fun _ h => (b.strip.rows _ h).cohort) late hv.2 (j.rim_self on)
      (j.row_resident (b.strip.rows _ hv) on)
  have claimAt (v : Time) (hv : v ∈ Set.Icc lo hi) (n : ℕ) (on : n < j.s.Q) : claim j z (n:ℤ) v := by
    have own := Doom.own (b.strip.rows _ hv) on
    exact ⟨own.2,Doom.raw own⟩
  refine ⟨fun k k0 kQ => ?_,⟨m,rfl,?_,?_,?_⟩,fun i im mi k k0 kQ => ?_⟩
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have on : n < j.s.Q := by omega
    rw [e,mid]
    refine ⟨claimAt hi in1 n on,⟨(claimAt hi in1 n on).1,doom n on,?_⟩,cold hi in1 mat1 n on,Doom.crest r1 on⟩
    have i := Nat.lt_of_succ_lt b.strip.inside.2
    have move := pitch_distance (n:=j.s.Q-1) r1.2.1 on (j.s.Q/2) i (by omega) (by omega)
    have h := b.late
    have age : 4*j.s.Q ≤ j.s.U := le_add_self
    unfold belowAt at h
    change j.s.U-2*j.s.Q < (stateRow j.r j.h z hi n).age.val
    simp only [ite_true] at h
    omega
  · rw [mid]
    exact claimAt _ in0 _ (by omega)
  · rw [mid]
    exact cold _ in0 mat0 _ (by omega)
  · rw [mid]
    exact b.strip.low _ ⟨in0.1,lt_of_lt_of_le (lt_add_one _) step.le⟩
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le k0
    refine b.strip.marked (lt_of_le_of_lt le_rfl mat1) (fun n on => ⟨doom n on,?_⟩) ((date_le.mpr im).trans_eq e) ?_ (n := n) (by omega)
    · have inside := Nat.lt_of_succ_lt b.strip.inside.2
      have move := pitch_distance (n:=j.s.Q-1) r1.2.1 on (j.s.Q/2) inside (by omega) (by omega)
      have h := b.late
      have age : 4*j.s.Q ≤ j.s.U := le_add_self
      unfold belowAt at h
      simp only [ite_true] at h
      omega
    · rw [← e]
      calc date a (m+1) ≤ date a (i+highN j.s) := date_le.mpr mi
        _ = date a i+1*j.s.high := by rw [date_add,high_cast,one_mul]
        _ < date a i+100*j.s.high := by
          gcongr
          norm_num

/-- The end of a stretch is a whole date, so `fresh_of_stretch` applies to every strip which begins before it. -/
theorem stretch_date (b : Stretch j z lo hi (j.s.Q/2)) : ∃ n : ℕ, hi = n := by
  refine ⟨⌊hi⌋₊,le_antisymm ?_ (Nat.floor_le zero_le)⟩
  by_contra part
  push Not at part
  have H1 : (1:Time) ≤ j.s.high := by
    rw [← high_cast]
    exact_mod_cast (low_pos j.s).trans_le (low_high j.s)
  have up : hi < ((⌊hi⌋₊:ℕ):Time)+1 := Nat.lt_floor_add_one hi
  have l : lo ≤ ((⌊hi⌋₊:ℕ):Time) :=
    (lt_of_add_lt_add_right (((add_le_add le_rfl H1).trans b.time).trans_lt up)).le
  have low := b.strip.low _ ⟨l,part⟩
  have h := b.late
  simp only [ite_true] at h
  unfold belowAt at h low
  have same : stateRow j.r j.h z hi (j.s.Q/2) = stateRow j.r j.h z ((⌊hi⌋₊:ℕ):Time) (j.s.Q/2) :=
    congrArg j.r.state (j.gridline _ hi)
  rw [same] at h
  exact h low

end fresh

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {c T : Time}

end
end Gacs.Paper.SteadyBirth
