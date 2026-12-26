module

public import Wait.Stand
public import Wait.Past
public import Wait.Turned
public import Wait.Between

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.2. Growing starts thirteen colony widths before the turnover.
From a whole row in Growing the next capture comes within four passages; until then a column is
still in Growing or has just started over. So its ages do no work up to the next capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a t w d A E M : Time} {i k : ℕ} {r : Bool}

theorem big_compute (j : MachineStage g) :
    10000000000000000000000000000000000000000*j.s.Q ≤ j.s.compute := by
  have hi : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans
      (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ p))
  have K : 0 < j.s.plan.K := by
    by_contra! zero
    have none : j.s.compute = 0 := by unfold Level.compute; rw [Nat.le_zero.mp zero]; ring
    have := (Stage.WindowCost.sizes j.s (((by decide : 400000000 ≤ Lift21.wideEnough)).trans (Assembly.receiver.room g))).2.2
    omega
  have h' := h.trans (Nat.le_mul_of_pos_left _ K)
  refine h'.trans (le_of_eq ?_)
  unfold Level.compute
  ring

/-- **A clean column in Growing at M**: for the next fourteen passages it is still there, or it has just
started over. -/
theorem rest (ed : Phase.Flank.Side j o r i a E) (floor : a+20000000000*j.s.high ≤ M)
    (late : j.s.growing ≤ posAge j (Phase.Flank.P j o r i) M) (Mt : M ≤ t) (tE : t ≤ E)
    (near : t ≤ M+14*length j.s) :
    j.s.growing ≤ posAge j (Phase.Flank.P j o r i) t ∨
      posAge j (Phase.Flank.P j o r i) t ≤ 100000000000000000000000000*j.s.Q := by
  by_contra! bad
  have wide := Debit.broadWidth j
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have here := (Phase.Flank.Side.holds ed (m:=Spine.edge j.s r i) (floor.trans Mt) tE
    (by unfold Stage.around; omega)).1
  have span : t ≤ M+((20000000000000000000*j.s.Q:ℕ):Time)*Pace.block j := by
    refine near.trans (add_le_add le_rfl ?_)
    unfold length halfRead Pace.block
    push_cast
    have := zero_le (a:=(j.s.Q:Time)*j.s.high)
    rify at this ⊢
    nlinarith only [this]
  have back := (side_back ed _ floor Mt tE span here (by omega) (by omega)).2.1
  omega

theorem rest_idle (h : j.s.growing ≤ k ∨ k ≤ 100000000000000000000000000*j.s.Q) :
    Systematic.Rest.idleAge j.s k := by
  have wide := Debit.broadWidth j
  have := big_compute j
  unfold Systematic.Rest.idleAge
  omega

/-- **The next capture is near.** From a whole row in Growing it takes at most four passages. -/
theorem soon {M : ℕ} (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (ed : Phase.Flank.Side j o r i a E) (floor : a+20000000000*j.s.high ≤ (M:Time))
    (late : j.s.growing ≤ posAge j (Phase.Flank.P j o r i) M)
    (row : members j.r j.h o M)
    (none : ∀ c, (M:Time) ≤ c+j.s.high → c < E → ¬captures j.r j.h o c) :
    E ≤ (M:Time)+4*length j.s := by
  by_contra! far
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have mid : j.s.Q/2 < j.s.Q := by omega
  have on : Spine.edge j.s r i < j.s.Q := 
    edgeInside j.s (ed.geom (k:=i) (by unfold Stage.around; omega)).1 r
  obtain ⟨A,lo,hi,launch,heat⟩ := f.peak (le_self_add.trans early) far.le
  have MA : (M:Time) ≤ A := le_self_add.trans lo
  have AE : A < E := lt_of_le_of_lt hi (lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)) far)
  have rowA := launch A ⟨le_rfl,le_self_add⟩
  have warm : fullHeat j o A := fun k ink =>
    ⟨Sprout.stamped rowA (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  have mem := one_period rowA warm
  have hot := heat _ on
  change _ ≤ min (posAge j (pitch j o (Spine.edge j.s r i)) A)
    (j.s.U-posAge j (pitch j o (Spine.edge j.s r i)) A) at hot
  have young := rest ed floor late MA AE.le (hi.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
  change j.s.growing ≤ posAge j (pitch j o (Spine.edge j.s r i)) A ∨
    posAge j (pitch j o (Spine.edge j.s r i)) A ≤ _ at young
  have one := pitch_distance (n:=j.s.Q) mem.2.1 on _ mid (by omega) (by omega)
  change (stateRow j.r j.h o A (j.s.Q/2)).age.val ≤
    posAge j (pitch j o (Spine.edge j.s r i)) A+_ at one
  have two := pitch_distance (n:=j.s.Q) row.2.1 mid _ on (by omega) (by omega)
  change posAge j (pitch j o (Spine.edge j.s r i)) M ≤
    (stateRow j.r j.h o M (j.s.Q/2)).age.val+_ at two
  change j.s.growing ≤ posAge j (pitch j o (Spine.edge j.s r i)) M at late
  obtain ⟨z,m,Mz,zm,Mm',mA,entry,anchor,cold⟩ :=
    f.left_anchor early MA AE.le row (by omega) mem (by omega)
  have mA' : (m:Time)+1 ≤ A := by
    have le := Nat.le_floor mA
    have ne : m ≠ ⌊A⌋₊ := fun eq => cold (by rw [eq]; exact (grid j o A).mp warm)
    have lt : m+1 ≤ ⌊A⌋₊ := lt_of_le_of_ne le ne
    exact_mod_cast (Nat.cast_le (α:=Time).mpr lt).trans (Nat.floor_le zero_le)
  have Mm : (M:Time) ≤ m := Nat.cast_le.mpr Mm'
  obtain ⟨c,zc,cA,got⟩ := f.between (early.trans Mm) (by rwa [Nat.ceil_natCast]) mA' AE.le
    (fun k ink => ⟨(warm k ink).1,heat k (bulk ink).site⟩) zm anchor entry (by
      unfold length at hi
      rify at hi next Mz half pos ⊢; linarith only [hi,next,Mz,half,pos])
  exact none c (Mz.trans (add_le_add_left zc _)) (cA.trans_lt AE) got

/-- **Idle up to the next capture.** -/
theorem idle_until {M : ℕ} (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (ed : Phase.Flank.Side j o r i a E) (floor : a+20000000000*j.s.high ≤ (M:Time))
    (late : j.s.growing ≤ posAge j (Phase.Flank.P j o r i) M)
    (row : members j.r j.h o M)
    (none : ∀ c, (M:Time) ≤ c+j.s.high → c < E → ¬captures j.r j.h o c) :
    ∀ t ∈ Set.Icc (M:Time) E, Systematic.Rest.idleAge j.s (posAge j (Phase.Flank.P j o r i) t) :=
  fun _ dt => rest_idle (rest ed floor late dt.1 dt.2 (dt.2.trans ((soon f early ed floor late row
    none).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))))

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.soon
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.idle_until
