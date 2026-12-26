module

public import Gacs.Paper.Frontier.Road23
public import Gacs.Paper.Frontier.Local23
public import Gacs.Paper.Uniform.LiveBay23

/-! §18. The listening rule of the relay on real cells, and the delivery it buys. What
is asked of the receiver is only that this one cell is open, listening and hears its
lane at the rows it reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23 Local23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- This cell can take a tap from side `d` at the row read at `u`. -/
structure Ear (x : ℤ) (d : Bool) (u : Time) : Prop where
  early : ageAt j x u < j.s.compute
  receiving : (Caller.bank a.frame j.n (j.h x u)).latch.receiving = true
  steady : Seal23.resetting j.s (ageAt j x u) = false
  open' : Seal23.listening j.s (ageAt j x u) = true
  heard : Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) d = true

variable {a j} {w : Way} {lo hi v : Time} (r : Route a j w lo hi) {m : ℕ}
include r

theorem listening (hm : m < j.s.Q) (top : v ≤ hi)
    (ear : ∀ u, lo ≤ u → u < v → Ear a j (w.site (Relay23.receiver (road a j w) m)) (!w.k) u) :
    Relay23.Listening (road a j w) lo v m := by
  have q := r.form.bounds
  have fl := Way.flat r.form
  have o : Relay23.orient (road a j w) m < j.s.Q := by
    change (if w.k then m else j.s.Q-1-m) < j.s.Q; split <;> omega
  unfold Relay23.Listening
  dsimp only
  have ix : Relay23.receiver (road a j w) m = w.n-j.s.Q+Relay23.orient (road a j w) m := rfl
  generalize Relay23.receiver (road a j w) m = i at ear ix ⊢
  have on : i < w.n := by omega
  have ld : Relay23.land (road a j w) i = true := decide_eq_true (show w.seam ≤ i by omega)
  intro u t lu tv sw ur read
  have ut := read.before
  have d : u ∈ Set.Icc lo hi := ⟨lu,ut.le.trans (tv.trans top)⟩
  have e := ear u lu (ut.trans_le tv)
  have live := r.live i on t ⟨lu.trans ut.le,tv.trans top⟩
  have call : PhysicalRead j.A (w.site i) u t := by
    have ex : ∃ u, PhysicalRead j.A (w.site i) u t :=
      Rail23.before j (lu.trans_lt ut) (r.tests i on t ⟨lu.trans ut.le,tv.trans top⟩) sw
        (fun v d => r.live i on v ⟨d.1,d.2.le.trans (tv.trans top)⟩)
    have z := ex.choose_spec
    have c : (road a j w).read i t = ex.choose := dite_eq_left ex
    rwa [← c,← ur] at z
  have mem := (r.member i on u d).mpr (.inr (by omega))
  obtain ⟨old,sel⟩ := selectStep a j call live mem e.early
  have tap := listens (s:=j.s) (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) u))
    _ _ w.k _ _ (Caller.bank a.frame j.n (j.h (w.site (i+1)) u)).narrow
    (Relay23.lineBox (road a j w) i u .util) sel
    ((congrArg (fun m : Memory => m.latch.receiving) old).trans e.receiving) e.steady e.open' e.heard
  have op : Relay23.operation (road a j w) i u =
      Pace23.step (Pace23.atLevel j.s) (wipeView (rowAt a j (w.site i) u)) w.k true := by
    change Pace23.step _ _ _ (Relay23.land (road a j w) i) = _
    rw [ld]; rfl
  have step : Pace23.step (Pace23.atLevel j.s) (wipeView (rowAt a j (w.site i) u)) w.k true =
      Pace23.step (Pace23.atLevel j.s) (rowAt a j (w.site i) u) w.k true := step_wipe _ _ _ _
  have scalar := fun b => (tap.1 b).trans
    ((value_local (s:=j.s) (rowAt a j (w.site i) u) w.k b _ _
      (Caller.bank a.frame j.n (j.h (w.site (i-1)) u)).narrow _
      (Caller.bank a.frame j.n (j.h (w.site (i+1)) u)).narrow (fun c pe => by
        have rear := (survey r).rear i on u d
        rcases Nat.eq_zero_or_pos i with z|z
        · rw [ite_eq_left z] at rear
          have ld' : decide (w.seam ≤ i) = true := ld
          change Pace23.port _ (wipeView (rowAt a j (w.site i) u)) w.k (decide (w.seam ≤ i)) true = none at rear
          rw [ld'] at rear
          exact absurd (rear.symm.trans pe) (by simp)
        obtain ⟨i,rfl⟩ : ∃ q, i = q+1 := ⟨i-1,by omega⟩
        exact (prev r on d).2.2.2)).trans
      (congrArg (fun m : Memory => Relay23.value w.k m.narrow _ _ _ _) old))
  refine ⟨fun pay b => ?_,?_⟩
  · unfold Relay23.command
    rw [op,ld,step]
    cases pay with
    | false => exact scalar b
    | true =>
      refine (twin_tap _ _ _).trans ((scalar b).trans ?_)
      exact (value_twin (s:=j.s) (rowAt a j (w.site i) u) w.k b _ _ _).symm
  rw [op,step]
  refine tap.2.trans ?_
  have oldmark : ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) u)).center.old.latch.port (!w.k)).adj =
      Relay23.marked (road a j w) i u := (congrArg (fun m : Memory => (m.latch.port (!w.k)).adj) old).trans rfl
  rw [oldmark]; rfl

/-- §18: within 200 Q dwells of opening, the listening cell holds one word its sender
really showed, or a blank when there is no sender, and keeps that to the end. -/
theorem delivered (hm : m < j.s.Q)
    (range : v ∈ Set.Icc (Relay23.short (cards a j) lo) hi)
    (ear : ∀ u, lo ≤ u → u < v → Ear a j (w.site (Relay23.receiver (road a j w) m)) (!w.k) u) :
    ∀ t ∈ Set.Icc (Relay23.short (cards a j) lo) v, Relay23.received (road a j w) lo m t := by
  obtain ⟨_,t,-,small,-,-,keep⟩ := Relay23.service (road a j w) lo hi (survey r) (effects r) m hm v
    range (listening r hm range.2 ear)
  exact fun q d => keep q ⟨small.trans d.1,d.2⟩

#print axioms listening
#print axioms delivered
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
