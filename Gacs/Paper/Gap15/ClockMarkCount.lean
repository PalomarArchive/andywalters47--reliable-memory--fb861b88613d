module

public import Gacs.Paper.Gap15.ClockDoomMove
public import Gacs.Paper.Gap15.ClockDoomHole
public import Gacs.Paper.Gap15.ClockBodyDrift
public import Gacs.Paper.Gap15.RimStrip
public import Gacs.Paper.Gap15.ClockCohort
public import Gacs.Paper.S17.WholePort
public import Gacs.Paper.S17.MarkTrace
public import Gacs.Paper.S17.ClockContact

/-! CLAUDE_1, 23 December 2026. §16.4 → §20.2. In a row whose members are all marked the counts of like-marked
neighbours grow by one every two dwells, so the center has a full run of marks after 84 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.unusedTactic false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {e : ℝ} {j : Stage p e} {o x y : ℤ} {a b c t u w : Time} {i k n : ℕ} {dir : Bool}

/-- The count of a member after a call is the one computed in the call. -/
theorem depth_out {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (mem : z.kind = .member) (dir : Bool) : z.doomDepth dir = Control.fieldCount i Control.doomTrack dir := by
  obtain ⟨x,eq⟩ := f.on (by rw [mem]; decide)
  have keep : (Control.put (Control.assembled i (Control.change i)) x).doomDepth =
      (Control.assembled i (Control.change i)).doomDepth := by
    unfold Control.put; split <;> rfl
  rw [eq,keep]; rfl

/-- Beside a linked neighbour with the same mark the count is one more than the neighbour's, or full. -/
theorem count_up {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (mem : z.kind = .member) (port : Control.fieldPort i dir)
    (same : i.center.2.core.val.doomed = (i.side dir).2.core.val.doomed) :
    healSpan ≤ (z.doomDepth dir).val ∨ ((i.side dir).2.doomDepth dir).val < (z.doomDepth dir).val := by
  have g : Control.fieldCount i Control.doomTrack dir =
      Thirteen.count ((i.side dir).2.doomDepth dir).val.succ := ite_eq_left ⟨port,same⟩
  rw [depth_out f mem dir,g]
  change healSpan ≤ min healSpan (max 1 ((i.side dir).2.doomDepth dir).val.succ) ∨
    _ < min healSpan (max 1 ((i.side dir).2.doomDepth dir).val.succ)
  omega

/-- Each state of a member comes from a call on a reading less than two dwells old. -/
theorem call_back (run : MemberRun j.A y a b) (view₀ : viewed j.A y t) (ac : a ≤ c)
    (lo : c+2*j.A.M.P.upper ≤ t) (hi : t ≤ b) :
    ∃ w, c ≤ w ∧ w < t ∧ Control.Follows (j.readControl y w) (j.cell (j.A.h y t)).2 := by
  have date : t ∈ Set.Icc a b := ⟨ac.trans (le_self_add.trans lo),hi⟩
  have warm : j.A.M.P.upper ≤ t := by
    refine le_trans ?_ lo
    rw [two_mul]
    exact le_add_self.trans le_add_self
  obtain ⟨w,wt,near₀,read⟩ := recent_input j.ground view₀ (run.active date) warm
  exact ⟨w,le_of_add_le_add_right (lo.trans near₀.le),wt,j.physical (atTime j.A.h w) y _ read⟩

/-- In a row marked for 2n dwells the counts to the right are above n or full. -/
theorem row_count (rows : ∀ w ∈ Set.Icc c b, members j.r j.h o w)
    (marks : ∀ w ∈ Set.Icc c b, ∀ k < j.s.Q, (stateRow j.r j.h o w k).doomed = true)
    (seen : ∀ k < j.s.Q, ∀ w ∈ Set.Icc c b, viewed j.A (Nineteen.place j.s o k) w) (cb : c ≤ b) (n : ℕ) :
    ∀ k, k+n < j.s.Q → ∀ t ∈ Set.Icc (c+(n:Time)*(2*j.A.M.P.upper)) b,
      healSpan ≤ ((j.cell (j.A.h (Nineteen.place j.s o k) t)).2.doomDepth true).val ∨
        n < ((j.cell (j.A.h (Nineteen.place j.s o k) t)).2.doomDepth true).val := by
  induction n with
  | zero =>
    intro k _ t _
    exact .inr ((j.cell (j.A.h (Nineteen.place j.s o k) t)).2.doomDepth true).property.1
  | succ n ih =>
    intro k on t ht
    have k₀ : k < j.s.Q := by omega
    have k₁ : k+1 < j.s.Q := by omega
    have start : c+(n:Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper ≤ t :=
      (by push_cast; ring : c+(n:Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper =
        c+((n+1:ℕ):Time)*(2*j.A.M.P.upper)) ▸ ht.1
    have dt : t ∈ Set.Icc c b := ⟨le_self_add.trans ht.1,ht.2⟩
    have up₀ : 0 < j.A.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
    have test {w : Time} (dw : w ∈ Set.Icc c b) : guard j.A.M j.A.h (Nineteen.place j.s o k) w true :=
      (seen k k₀ w dw w le_rfl (lt_add_of_pos_right _ up₀)).2
    have run : MemberRun j.A (Nineteen.place j.s o k) c b :=
      ⟨j.ground,cb,fun w h => ((rows w h).2.2 k k₀).2,fun _ h => test h⟩
    obtain ⟨w,cw,wt,act⟩ := call_back run (seen k k₀ t dt) le_self_add start ht.2
    have dw : w ∈ Set.Icc c b := ⟨le_self_add.trans cw,wt.le.trans ht.2⟩
    have next : Gap15.near j.A (Nineteen.place j.s o k) true = Nineteen.place j.s o (k+1) := (j.pitch_next o k).1
    have peer : member j.A (Gap15.near j.A (Nineteen.place j.s o k) true) w := by
      rw [next]
      exact ((rows w dw).2.2 (k+1) k₁).2
    have see := j.contact_at (run.live w dw) peer (test dw)
    have off : ¬endCell true (j.A.F (j.h (Nineteen.place j.s o k) w)).toHead := by
      have idx : index (j.A.F (j.h (Nineteen.place j.s o k) w)).toHead = (k:ℤ) := (rows w dw).cohort.1.2 k k₀
      rw [endCell,idx]
      unfold endAddr
      simp only [ite_true]
      have : ((k:ℤ)+1) < (j.s.Q:ℤ) := by exact_mod_cast k₁
      change ¬(k:ℤ) = (j.s.Q:ℤ)-1
      omega
    have link := ((j.cohort_port k₀ (rows w dw).cohort true).resolve_left off).2.1
    have port : Control.fieldPort (j.readControl (Nineteen.place j.s o k) w) true := by
      refine ⟨⟨⟨see.1 link.2.2.2.1,?_⟩,off⟩,run.live w dw,?_⟩
      · change siblings (j.occupant (Nineteen.place j.s o k) w)
          ((j.readControl (Nineteen.place j.s o k) w).side true).2.repair.toCell true
        rw [show (j.readControl (Nineteen.place j.s o k) w).side true = _ from see.2]
        exact link
      change ((j.readControl (Nineteen.place j.s o k) w).side true).2.kind = .member
      rw [show (j.readControl (Nineteen.place j.s o k) w).side true = _ from see.2]
      exact peer
    have side : (j.readControl (Nineteen.place j.s o k) w).side true =
        j.cell (j.A.h (Nineteen.place j.s o (k+1)) w) := by rw [←next]; exact see.2
    have up := count_up act (run.live t dt) port (by
      rw [side]
      exact (marks w dw k k₀).trans (marks w dw (k+1) k₁).symm)
    rw [side] at up
    have old := ih (k+1) (by omega) w ⟨cw,dw.2⟩
    omega

namespace Doom
open Seventeen.Locus

/-- A row that is whole since long, unfrozen now and marked for 100 dwells is cold. -/
theorem coldRow.of_rows (mature : a+2817*j.s.high < t)
    (rows : ∀ w ∈ Set.Icc a t, members j.r j.h o w) (clean : j.rimClear o a t)
    (cold : ∀ y, belonging j.A o y t → (j.r.state (j.h y t)).frozen.val = 0)
    (marks : ∀ u ≤ t, t < u+100*j.s.high → ∀ n < j.s.Q, (stateRow j.r j.h o u n).doomed = true) :
    coldRow j o t := by
  have more {m n : Time} (h : m ≤ n) : m*j.s.high ≤ n*j.s.high := mul_le_mul_of_nonneg_right h zero_le
  refine ⟨cold,fun v lo hi => ⟨rows v ⟨?_,lo⟩,fun y g => ?_,fun y g mid => ?_⟩⟩
  · have one : j.s.high ≤ 2817*j.s.high := by simpa only [one_mul] using more (show (1:Time) ≤ 2817 by norm_num)
    exact (lt_of_add_lt_add_right ((add_le_add_right one a).trans_lt (mature.trans hi))).le
  · obtain ⟨n,on,rfl⟩ := aligned g
    refine marks v lo (hi.trans_le (add_le_add_right ?_ _)) n on
    simpa only [one_mul] using more (show (1:Time) ≤ 100 by norm_num)
  obtain ⟨n,on,rfl⟩ := aligned g
  have deep : a+2816*j.s.high < v := by
    refine lt_of_add_lt_add_right (a:=j.s.high) (lt_of_eq_of_lt ?_ (mature.trans hi))
    ring
  obtain ⟨c,vc⟩ : ∃ c, v = c+84*j.s.high :=
    ⟨v-84*j.s.high,(tsub_add_cancel_of_le ((more (by norm_num)).trans (le_add_self.trans deep.le))).symm⟩
  have ac : a+2*j.s.high < c := by
    refine lt_of_add_lt_add_right (a:=84*j.s.high) (lt_of_le_of_lt ?_ (vc ▸ deep))
    rw [add_assoc,←add_mul]
    exact add_le_add_right (more (by norm_num)) _
  have cv : c ≤ v := vc ▸ le_self_add
  have full := row_count (j:=j) (o:=o) (c:=c) (b:=v)
    (fun w h => rows w ⟨(le_self_add.trans ac.le).trans h.1,h.2.trans lo⟩)
    (fun w h => marks w (h.2.trans lo) (by
      refine lt_of_lt_of_le hi ?_
      rw [vc,add_assoc]
      refine add_le_add h.1 ?_
      calc 84*j.s.high+j.s.high = 85*j.s.high := by ring
        _ ≤ _ := more (by norm_num)))
    (fun k ok w h => j.rim_view clean (j.rim_self ok) (not_le.mpr (ac.trans_le h.1)) (h.2.trans lo)) cv 42 n
    (by
      change (stateRow j.r j.h o v n).addr.val = center j.s at mid
      rw [raw g,center] at mid
      have := (stages j.s).1
      omega)
    v ⟨by
      rw [vc]
      refine add_le_add_right ?_ _
      change ((42:ℕ):Time)*(2*j.s.high) ≤ 84*j.s.high
      refine le_of_eq ?_
      push_cast
      ring,le_rfl⟩
  have cap := ((j.data (Nineteen.place j.s o n) v).doomDepth true).property.2
  change healSpan ≤ ((j.data (Nineteen.place j.s o n) v).doomDepth true).val ∨
    42 < ((j.data (Nineteen.place j.s o n) v).doomDepth true).val at full
  have hh : healSpan = 43 := rfl
  exact ⟨true,le_antisymm cap (by omega)⟩

end Doom
end Stage
end
end Gacs.Paper.Frontier
