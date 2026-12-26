module

public import Renewal21.Closed
public import Gacs.Paper.Gap15.ClockDoomDecision

/-! §16.4 to §20.2. Before any terminal pitch, all late memberships
persist. At a terminal pitch the closed-row argument contradicts the
actual settled end. No candidate cover or expiry bound is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15 Seventeen.Locus
namespace Doom
variable {j}

structure Retiring (j : Stage p e) (home : ℤ) (a b stop : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  start : j.RimStrip home a b k
  mature : a+2817*j.s.high < b
  high : ¬j.belowAt home k b
  dry : j.rimClear home a stop
  ban : ∀ t ∈ Set.Ioc b stop, ¬j.physicalConversion home t
  low : settled j.r j.h home stop
  retiring : agreed j home b

namespace Retiring
variable {home : ℤ} {stop : Time} (r₀ : Retiring j home a b stop k)
include r₀
theorem warm : a+2*j.s.high ≤ b :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817)
    zero_le)).trans r₀.mature.le

theorem before : a ≤ b := le_self_add.trans r₀.warm

theorem base : intact j home b := by
  have row := r₀.start.rows b ⟨r₀.before,le_rfl⟩
  refine ⟨row,fun n on => ⟨?_,r₀.retiring n on⟩⟩
  have i := Nat.lt_of_succ_lt r₀.start.inside.2
  have move := pitch_distance (n:=j.s.Q-1) row.2.1 on k i (by omega) (by omega)
  have h := r₀.high
  have age : 4*j.s.Q ≤ j.s.U := le_add_self
  unfold belowAt at h
  change j.s.U-2*j.s.Q < (stateRow j.r j.h home b n).age.val
  omega

theorem safe : j.pitchGuard home a stop := by
  intro i l t d
  rcases le_total t b with h|h
  · exact r₀.start.safe i l _ ⟨d.1,h⟩
  have before : a+j.s.high < b :=
    lt_of_le_of_lt (add_le_add le_rfl (by
      have h := mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 2817)
        (zero_le : 0 ≤ j.s.high)
      rwa [one_mul] at h)) r₀.mature
  exact r₀.dry _ (j.rim_self l) _ (before.trans_le h) d.2

theorem cold (date : t ∈ Set.Icc b stop)
    (old : ∀ w ∈ Set.Icc b t, intact j home w) : coldRow j home t := by
  have rows : ∀ w ∈ Set.Icc a t, members j.r j.h home w := by
    intro w h
    rcases le_total w b with k|k
    · exact r₀.start.rows _ ⟨h.1,k⟩
    exact (old _ ⟨k,h.2⟩).1
  have clean : j.rimClear home a t :=
    fun y m v l h => r₀.dry y m v l (h.trans date.2)
  refine coldRow.of_rows (r₀.mature.trans_le date.1) rows clean ?_ ?_
  swap
  · intro u ut near n on
    rcases le_total b u with bu|ub
    · exact ((old u ⟨bu,ut⟩).2 n on).2
    exact r₀.start.marked r₀.mature (fun n on => ⟨(r₀.base.2 n on).2,(r₀.base.2 n on).1⟩) ub
      (date.1.trans_lt near) on
  intro y g
  obtain ⟨i,on,rfl⟩ := aligned g
  exact j.thawed_rim clean (fun n k z d => r₀.safe n k z ⟨d.1,d.2.trans date.2⟩)
    (fun _ h => (rows _ h).cohort) (r₀.mature.trans_le date.1) le_rfl (j.rim_self on)
    (j.row_resident (old _ ⟨date.1,le_rfl⟩).1 on)

theorem early (date : t ∈ Set.Icc b stop)
    (old : ∀ w ∈ Set.Icc b t, intact j home w) (on : n < j.s.Q) :
    (stateRow j.r j.h home t n).age.val ≠ j.s.U-1 := by
  intro terminal
  have now := old _ ⟨date.1,le_rfl⟩
  have guard := r₀.cold date old
  refine closed_exit r₀.start.fund r₀.dry (lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817) zero_le))
    (r₀.mature.trans_le date.1)) date.2
    (fun s h => r₀.ban s ⟨date.1.trans_lt h.1,h.2⟩) r₀.low now.1 ?_ guard
  intro x d m
  have h : belonging j.A home x t := ⟨d,m⟩
  obtain ⟨i,l,rfl⟩ := aligned h
  refine ⟨(now.2 i l).1,(now.2 i l).2,fun mid => ⟨?_,guard.1 _ h⟩⟩
  change (stateRow j.r j.h home t i).addr.val = center j.s at mid
  rw [raw h,center] at mid
  have eq : i = j.s.Q/2 := by omega
  subst i
  have age := crest now.1 on
  have own_lt : (stateRow j.r j.h home t (j.s.Q/2)).age.val < j.s.U :=
    (stateRow j.r j.h home t (j.s.Q/2)).age.isLt
  change (stateRow j.r j.h home t (j.s.Q/2)).age.val = j.s.U-1
  omega

theorem keep (on : n < j.s.Q) (date : b < v) (hi : v ≤ stop)
    (held : ∀ w ∈ Set.Ico b v, intact j home w) :
    member j.A (Nineteen.place j.s home n) v ∧
    ripe (stateRow j.r j.h home v n) := by
  let y := Nineteen.place j.s home n
  let P := fun z => (j.A.F z).kind = .member ∧ ripe (j.A.F z).toCell
  have priorGood (w : Time) (h : w ∈ Set.Ico b v) : P (j.h y w) :=
    ⟨((held w h).1.2.2 n on).2,(held w h).2 n on⟩
  by_cases prev : switch j.h y v
  case neg =>
    by_contra present
    obtain ⟨t,bt,tv,sw,absent,_⟩ := firstExit (x:=y) (P:=P)
      j.ground.regular.right j.ground.regular.finite date.le (priorGood b ⟨le_rfl,date⟩) present
    have eq := le_antisymm tv (le_of_not_gt fun f => absent (priorGood t ⟨bt.le,f⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt date) prev
  have was : P (j.h y u) := by
    rcases le_total b u with h|h
    · exact priorGood _ ⟨h,step.1⟩
    change P (j.A.h y u)
    rw [←throughout j.ground.regular.right step h date]
    exact priorGood b ⟨le_rfl,date⟩
  have active : (j.A.F (j.h y u)).kind.live := by rw [was.1]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨t,ut,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (r₀.safe n on v ⟨r₀.before.trans date.le,hi⟩)
  have warm : a+j.M.P.upper ≤ v :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans (r₀.warm.trans date.le)
  have pos := j.M.P.pos
  have weak : t ∈ Set.Ico a v :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have still (w : Time) (h : w ∈ Set.Ico t v) : j.h y t = j.h y w :=
    (throughout j.ground.regular.right step ut.le weak.2).trans
      (throughout j.ground.regular.right step (ut.le.trans h.1) h.2).symm
  have old : members j.r j.h home t := by
    rcases le_total t b with l|l
    · exact r₀.start.rows t ⟨weak.1,l⟩
    exact (held t ⟨l,weak.2⟩).1
  have early : max b t < v := max_lt date weak.2
  have same : stateRow j.r j.h home t n = stateRow j.r j.h home (max b t) n :=
    congrArg j.r.state (still _ ⟨le_max_right _ _,early⟩)
  have time' : max b t ∈ Set.Icc b stop :=
    ⟨le_max_left _ _,early.le.trans hi⟩
  have prev (w : Time) (g : w ∈ Set.Icc b (max b t)) : intact j home w :=
    held _ ⟨g.1,g.2.trans_lt early⟩
  have now := prev _ ⟨time'.1,le_rfl⟩
  apply advance (j.physical (atTime j.h t) y _ read) (old.2.2 n on).2
    (j.cohort_read on old.cohort (r₀.safe n on t ⟨weak.1,weak.2.le.trans hi⟩))
    ((r₀.cold time' prev).unclear (own old on) (le_max_right _ _) (early.trans time))
  · change ripe (stateRow j.r j.h home t n)
    rw [same];exact now.2 n on
  · change (stateRow j.r j.h home t n).frozen.val = 0
    rw [same];exact (r₀.cold time' prev).1 _ (own now.1 on)
  change (stateRow j.r j.h home t n).age.val ≠ j.s.U-1
  rw [same];exact r₀.early time' prev on

theorem extend (date : b < v) (hi : v ≤ stop)
    (held : ∀ w ∈ Set.Ico b v, intact j home w) : intact j home v := by
  have span := r₀.before.trans_lt date
  have seen (w : Time) (h : w ∈ Set.Ico a v) : Nineteen.cohort j.r j.h home w := by
    rcases le_total w b with l|l
    · exact (r₀.start.rows _ ⟨h.1,l⟩).cohort
    exact (held w ⟨l,h.2⟩).1.cohort
  have sur (i : ℕ) (g : i < j.s.Q) := r₀.keep g date hi held
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s home i) a v := by
    refine ⟨j.ground,span.le,?_,fun w h => r₀.safe i g w ⟨h.1,h.2.trans hi⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact (sur _ g).1
    exact ((seen w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h home v i).kind.live := by
    have m : (stateRow j.r j.h home v i).kind = .member := (sur i g).1
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h home v i) (stateRow j.r j.h home v (i+1)) true := by
    have link := j.glue_at (r:=true) r₀.start.fund (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next home i).1]; exact run _ g) (r₀.warm.trans date.le)
      (fun t y => by rw [(j.pitch_next home i).1]; exact (seen _ y).1.1.2 i g)
    rw [(j.pitch_next home i).1] at link
    exact link
  have indexAt (i : ℕ) (g : i < j.s.Q) :
      index (stateRow j.r j.h home v i).toHead = (i:ℤ) :=
    ((run i g).fixed (j.table r₀.start.fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i g)
  have row : Nineteen.cohort j.r j.h home v :=
    ⟨⟨⟨lives,bond⟩,indexAt⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,(sur _ g).1⟩⟩
  have paid := split_room j.s r₀.room
  refine ⟨FinishSpan.one_band paid row (.inl ?_),fun i g => (sur i g).2⟩
  intro i g
  have late : j.s.U-2*j.s.Q < (stateRow j.r j.h home v i).age.val := (sur i g).2.1
  change ¬(stateRow j.r j.h home v i).age.val < newRange j.s
  unfold newRange at *
  omega

theorem alive (v : Time) (h : v ∈ Set.Icc b stop) :
    intact j home v := by
  let P := fun c : Config ℤ j.L.S =>
    members j.r (fun z _ => c z) home 0 ∧
    ∀ i < j.s.Q, ripe (j.r.state (c (Nineteen.place j.s home i)))
  refine row_induction (g:=j.h) j.gridline P ?_ h
  intro u d old
  rcases d.1.eq_or_lt with rfl|l
  · exact r₀.base
  exact r₀.extend l d.2 old

/-- When the decoder already requires settled members at the end, there is
no deadline to prove and no demand on the far end of a growth arm. -/
theorem no_settlement (date : b ≤ stop) : False := by
  have now := r₀.alive stop ⟨date,le_rfl⟩
  exact old_not_low (j:=j) (o:=home) (a:=stop) (now.2 _ (half_in _)).1
    r₀.low.now.2


end Retiring

theorem cannot_retire (room : Lift21.wideEnough ≤ j.s.plan.R)
    (strip : j.RimStrip o a b k) (lead : a+(lead j.s:Time)*j.s.high ≤ b)
    (high : ¬j.belowAt o k b) (dry : j.rimClear o a v)
    (ban : ∀ t ∈ Set.Ioc b v, ¬j.physicalConversion o t)
    (low : settled j.r j.h o v) (bv : b ≤ v) : ¬agreed j o b :=
  fun all => Retiring.no_settlement ⟨room,strip,lateEnough lead,high,dry,ban,low,all⟩ bv

end Doom
end Stage
end
end Gacs.Paper.Frontier

