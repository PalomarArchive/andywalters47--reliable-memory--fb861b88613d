module

public import Middle22.MarkRun
public import Finish.Pair
public import Gacs.Paper.Gap15.ClockBodyDrift
public import Gacs.Paper.Gap15.ClockMarkCount

/-! CLAUDE_1, 23 December 2026. §17.2. One call near the end of a period, as it acts on marks and on the counts of
like-marked neighbours. A mark there is inherited only, and the call drops it when an unmarked neighbour on one side
has a full count behind it while the count on the other side is short. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Control
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e} {y : ℤ} {a b c t w : Time} {dir : Bool} {n m : ℕ}

/-- A count above one is at most one more than that of a linked neighbour. -/
theorem count_low {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (mem : z.kind = .member) (dir : Bool) : (z.doomDepth dir).val ≤ 1 ∨
      (Control.fieldPort i dir ∧ (z.doomDepth dir).val ≤ ((i.side dir).2.doomDepth dir).val+1) := by
  rw [depth_out f mem dir]
  by_cases ok : Control.fieldPort i dir ∧ (Control.doomTrack i.center.2).field = (Control.doomTrack (i.side dir).2).field
  · have g : Control.fieldCount i Control.doomTrack dir =
        Thirteen.count ((i.side dir).2.doomDepth dir).val.succ := ite_eq_left ok
    rw [g]
    refine .inr ⟨ok.1,?_⟩
    change min healSpan (max 1 ((i.side dir).2.doomDepth dir).val.succ) ≤ _
    omega
  have g : Control.fieldCount i Control.doomTrack dir = Thirteen.count 1 := ite_eq_right ok
  rw [g]
  left
  change min healSpan (max 1 1) ≤ 1
  omega

/-- A mark that comes out of a late call away from the decision was there before it, and was not cleared in it. -/
theorem mark_out {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (here : i.center.2.kind = .member) (mem : z.kind = .member)
    (late : j.s.U < (Control.cells i).center.age.val+7*j.s.Q)
    (off : (Control.cells i).center.age.val ≠ j.s.process) (flag : z.core.val.doomed = true) :
    i.center.2.core.val.doomed = true ∧ ¬Control.cleared i := by
  have life : i.center.2.kind.live := by rw [here]; trivial
  have occ : z.kind.live := by rw [mem]; trivial
  have fate := congrArg Head.doomed (f.head occ.1)
  rcases (f.survivor life occ).2 with ⟨_,d⟩|⟨_,safe,d⟩
  · rw [d] at fate
    change z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i at fate
    have notNow : ¬Control.decision i := fun h => off h.1
    rw [ite_eq_right notNow] at fate
    have hot := fate.symm.trans flag
    have stopped : ¬doomPhase j.s (Control.cells i).center.age.val := fun h => by
      have := h.2.2
      omega
    refine ⟨(Control.retained i stopped).symm.trans (headDoom_true i hot),fun c => ?_⟩
    exact Bool.false_ne_true ((headDoom_cleared i c).symm.trans hot)
  rw [d] at fate
  exact (safe (.inl (fate.symm.trans flag))).elim

/-- A neighbour in the control read is the cell at the neighbouring site. -/
theorem site_read (adj : (j.readControl y w).adjacent dir = true) :
    (j.readControl y w).side dir = j.cell (j.A.h (Gap15.near j.A y dir) w) := by
  change (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h w) y))).side dir = _
  change (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h w) y)).adjacent dir = true at adj
  refine congrArg j.cell ?_
  simp only [ports] at adj ⊢
  split at adj
  · rename_i h
    split
    · exact Gap15.contactSite (A:=j.A) (x:=y) (t:=w) (j:=dir) adj
    rename_i no
    exact absurd h.2 no
  contradiction

/-- Over n dwells the stored age of a member moves by at most 2n+2 ticks, up to a turn of the period. -/
theorem stored_drift (run : MemberRun j.A y a b) (short : b ≤ a+(n:Time)*j.s.high) {A B : ℕ}
    (ha : (j.occupant y a).age.val = A) (hb : (j.occupant y b).age.val = B) :
    (B ≤ A+(2*n+2) ∧ A ≤ B+(2*n+2)) ∨ A+j.s.U ≤ B+(2*n+2) ∨ B+j.s.U ≤ A+(2*n+2) := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks : g.n ≤ 2*n+2 := j.grid_span run g short
  have start : (j.occupant y (g.date 0)).age.val = A := by rw [g.first]; exact ha
  have all : ∀ c ≤ g.n, ((j.occupant y (g.date c)).age.val ≤ A+c ∧ A ≤ (j.occupant y (g.date c)).age.val+c) ∨
      A+j.s.U ≤ (j.occupant y (g.date c)).age.val+c ∨ (j.occupant y (g.date c)).age.val+j.s.U ≤ A+c := by
    intro c
    induction c with
    | zero => intro _; omega
    | succ c ih =>
      intro hc
      have old := ih (by omega)
      have pin : |Fourteen.offset (j.occupant y (g.date c)).age (j.occupant y (g.date (c+1))).age| ≤ 1 :=
        j.pin_step run g (i:=c) (by omega)
      have up := @on_upper j.s ⟨0⟩ _ _ pin
      have down := @on_lower j.s ⟨0⟩ _ _ pin
      change (j.occupant y (g.date (c+1))).age.val ≤ (j.occupant y (g.date c)).age.val+1 ∨
        ((j.occupant y (g.date c)).age.val = 0 ∧ (j.occupant y (g.date (c+1))).age.val = j.s.U-1) at up
      change (j.occupant y (g.date c)).age.val ≤ (j.occupant y (g.date (c+1))).age.val+1 ∨
        ((j.occupant y (g.date (c+1))).age.val = 0 ∧ (j.occupant y (g.date c)).age.val = j.s.U-1) at down
      have lt := (j.occupant y (g.date c)).age.isLt
      have lt' := (j.occupant y (g.date (c+1))).age.isLt
      have la : A < j.s.U := ha ▸ (j.occupant y a).age.isLt
      omega
  have fin := all g.n le_rfl
  rw [g.last,hb] at fin
  omega

/-- Along at most 21 links the stored age stays near the date U−2Q if it starts there. -/
theorem near_date {s : Level} {f : ℕ → Cell s} {N : ℕ} (size : 210 ≤ s.Q) (small : N ≤ 21)
    (links : ∀ n < N, siblings (f n) (f (n+1)) true)
    (hi : (f 0).age.val ≤ s.U-2*s.Q+170) (lo : s.U-2*s.Q ≤ (f 0).age.val+170) :
    ∀ n ≤ N, (f n).age.val ≤ s.U-2*s.Q+170+n ∧ s.U-2*s.Q ≤ (f n).age.val+170+n := by
  have big : s.stop+4*s.Q = s.U := rfl
  intro n
  induction n with
  | zero => intro _; omega
  | succ n ih =>
    intro hn
    obtain ⟨hi',lo'⟩ := ih (by omega)
    have near₀ : (f n).age.val ≤ (f (n+1)).age.val+1 ∧ (f (n+1)).age.val ≤ (f n).age.val+1 := by
      rcases (links n (by omega)).2.2.1 with w|w
      · rcases w.1 with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
      rcases w.crossing with ⟨_,p,q⟩|⟨_,p,q⟩ <;> omega
    omega
end
end Gacs.Paper.Frontier.Stage
