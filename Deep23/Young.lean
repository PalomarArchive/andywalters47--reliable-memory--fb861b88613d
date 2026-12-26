module

public import Soundings23.Row
public import Passage22.Stamp

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crown
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u w h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}
/-- On the intact prefix up to the first terminal reading the row remains
in one period. The hot entry pays for any retreat before thawing. -/
theorem crownPositive (strip : j.Intact o a b) (ab : a ≤ b)
    (hot : ∀ i < j.s.Q, 20000000002 < Phase.phase j (Nineteen.place j.s o i) a)
    (pre : ∀ t ∈ Set.Ico a b, ∀ i < j.s.Q, (stateRow j.r j.h o t i).age.val < j.s.U-1) :
    ∀ i < j.s.Q, 0 < (stateRow j.r j.h o b i).age.val := by
  have nonzero (i : ℕ) (on : i < j.s.Q) :
      0 < (stateRow j.r j.h o b i).age.val := by
    let x := Nineteen.place j.s o i
    let P (s : j.L.S) := 0 < (j.r.state s).age.val
    have initial : P (j.h x a) := lt_trans (by decide : 0 < 20000000002)
      ((hot i on).trans_le (min_le_left _ _))
    by_contra bad
    obtain ⟨v,av,vb,sw,off,ok⟩ := Seventeen.firstExit
      j.ground.regular.right j.ground.regular.finite ab initial bad
    have z : (stateRow j.r j.h o v i).age.val = 0 :=
      Nat.eq_zero_of_not_pos off
    have late : EarlyStrip.margin j a < v := by
      by_contra! early
      have run : MemberRun j.A x a v :=
        ⟨j.ground,av.le,fun t h => ((strip.held t ⟨h.1,h.2.trans vb⟩).2 i on).2,
          fun _ h => strip.safe i on _ ⟨h.1,h.2.trans vb⟩⟩
      have span : v ≤ a+10000000000*j.s.high := early.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2820:Time) ≤ 10000000000) zero_le) _)
      have back := Phase.priorPiece run span
      have none : Phase.phase j x v = 0 := by
        change min (stateRow j.r j.h o v i).age.val _ = 0
        rw [z, Nat.min_eq_left (Nat.zero_le _)]
      rw [none,zero_add] at back
      exact (hot i on).not_ge back
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite
      (zero_le.trans_lt av) sw
    have now := j.cohort_resident (strip.held v ⟨av.le,vb⟩) on
    have deep := EarlyStrip.deep late
    obtain ⟨here,lag,paid⟩ := j.late_prior strip.dry deep vb now next
    obtain ⟨_,guard⟩ := j.clear_view strip.dry _ _ deep vb now v le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,uv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here guard
    have early : u < v := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le uv
    have h : w ∈ Set.Ico a b := ⟨le_self_add.trans paid.le,next.1.trans_le vb⟩
    have old := j.cohort_resident (strip.held w ⟨h.1,h.2.le⟩) on
    have cold := j.cohort_cold strip.dry strip.safe strip.held (EarlyStrip.old late lag) h.2.le old
    have head := (j.data_eq (throughout j.ground.regular.right next wu.le early) 0).1
    have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨old.1,cold,.inl (ok w h.1 next.1),pre w h i on,.inr ((strip.held w ⟨h.1,h.2.le⟩).2 i on).2⟩
    obtain ⟨_,_,step⟩ := j.running_step 0 (j.physical _ _ _ hit) valid now
    have pos : 0 < (headAt j.r j.h ⟨x,w⟩).age.val := ok w h.1 next.1
    change (headAt j.r j.h ⟨x,v⟩).age.val = 0 at z
    rcases step with ⟨h₁,_⟩|⟨h₁,_⟩|⟨h₁,_⟩ <;>
      simp only [Twenty.age,zero_mul,add_zero,head] at h₁ <;> omega
  exact nonzero
open Thrust

theorem driftPos (r : MemberRun j.A x a b)
    (length : b ≤ a+(n:Time)*j.s.high)
    (safe : ∀ t ∈ Set.Ico a b, 0 < (j.A.F (j.h x t)).age.val) :
    (j.A.F (j.h x b)).age.val ≤ (j.A.F (j.h x a)).age.val + 2*n+2 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span r g length
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have l₀ := Nat.le_of_succ_le l
      have k : 0 < (age i).val := safe _ ⟨(g.point l₀).1,(g.strict i (i+1) (Nat.lt_succ_self _) l).trans_le (g.point l).2.1⟩
      have h := (ordinary_upper m).resolve_right (fun q => k.ne' q.1)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  omega


theorem upperAge (ab : a ≤ b) (strip : j.Intact o a b) (heat : Thrust.hot j o a)
    (size : b ≤ a+(n:Time)*j.s.high)
    (young : ∀ k < j.s.Q, (stateRow j.r j.h o a k).age.val+2*n+3 < j.s.U) :
    ∀ i < j.s.Q, (stateRow j.r j.h o b i).age.val ≤
      (stateRow j.r j.h o a i).age.val + 2*n+2 := by
  have warm (i : ℕ) (site : i < j.s.Q) : 20000000002 < Phase.phase j (pitch j o i) a :=
    lt_of_lt_of_le (by have := stockWidth j; omega : 20000000002 < 10000000000*j.s.Q) (heat i site)
  have prior (t : Time) (u : t ∈ Set.Icc a b)
      (cold : ∀ v ∈ Set.Ico a t, ∀ k < j.s.Q, (stateRow j.r j.h o v k).age.val < j.s.U-1)
      (i : ℕ) (site : i < j.s.Q) :
      (stateRow j.r j.h o t i).age.val ≤ (stateRow j.r j.h o a i).age.val + 2*n+2 := by
    have run : MemberRun j.A (pitch j o i) a t :=
      ⟨j.ground,u.1,fun r h => ((strip.held r ⟨h.1,h.2.trans u.2⟩).2 i site).2,
        fun _ h => strip.safe i site _ ⟨h.1,h.2.trans u.2⟩⟩
    apply driftPos run (u.2.trans size)
    intro v hv
    have inner : j.Intact o a v :=
      ⟨fun y hy r lo hi => strip.dry y hy r lo (hi.trans (add_le_add_left (hv.2.le.trans u.2) _)),
        fun k hk r hr => strip.safe k hk _ ⟨hr.1,hr.2.trans (hv.2.le.trans u.2)⟩,
        fun r hr => strip.held _ ⟨hr.1,hr.2.trans (hv.2.le.trans u.2)⟩⟩
    exact crownPositive inner hv.1 warm (fun r hr => cold _ ⟨hr.1,hr.2.trans hv.2⟩) i site
  apply prior b ⟨ab,le_rfl⟩
  intro u hu i ok
  by_contra! endAt
  have m : (stateRow j.r j.h o u i).age.val < j.s.U := Fin.isLt _
  obtain ⟨v,lo,hi,earlier,k,site,_,top⟩ := first_terminal hu.1 heat ok (by omega)
  have cap := prior v ⟨lo.le,hi.trans hu.2.le⟩ earlier k site
  have := young k site
  omega


theorem noRunIn (R : Soundings.Row j e)
    (beginAt : R.z+18*j.s.high+10*j.s.high ≤ a)
    (before : a ≤ R.T) (entry : launchRow j R.o a)
    (heat : Thrust.hot j R.o a)
    (young : ∀ k < j.s.Q, (stateRow j.r j.h R.o a k).age.val+2*n+3 < j.s.process) :
    a+(n:Time)*j.s.high < R.T := by
  by_contra! short
  have dry := R.dry
  have safe := Break.pitch_guard dry beginAt le_rfl
  have u : j.s.process+1 ≤ j.s.U := by
    have := stockWidth j
    unfold Level.U Level.stop Level.growing;omega
  have earned (t : Time) (v : t ∈ Set.Icc a R.T)
      (base : ∀ x ∈ Set.Icc a t, cohort j.r j.h R.o x) (k : ℕ) (site : k < j.s.Q) :
      (stateRow j.r j.h R.o t k).age.val < j.s.process := by
    have strip : j.Intact R.o a t :=
      ⟨fun y hy s lo hi => dry y hy s ((le_self_add.trans beginAt).trans_lt lo)
        (hi.trans (add_le_add_left v.2 _)),
       fun i ok w ww => safe i ok _ ⟨ww.1,ww.2.trans v.2⟩, base⟩
    have cap := upperAge v.1 strip heat (v.2.trans short)
      (fun i ok => (young i ok).trans_le (by omega)) k site
    have := young k site
    omega
  have keep : ¬Phase.HoldTest.departure j R.o a R.T := by
    rintro ⟨b,_,bt,held,k,site,w,aw,_,rd,_,_,top,_⟩
    have h := rd.before
    have bound := earned w ⟨le_self_add.trans aw.le,h.le.trans bt⟩
      (fun t ht => held t ⟨ht.1,ht.2.trans_lt h⟩) k site
    have z : (stateRow j.r j.h R.o w k).age.val = j.s.U-1 := top.1
    omega
  have stable := Phase.HoldTest.hold safe entry keep
  have price := R.signal.2.2.2.1
  obtain ⟨k,on,loc⟩ := Cradle.Splice.spot R.mem
  rw [loc] at price
  exact (earned R.T ⟨before,le_rfl⟩ stable k on).not_ge (le_self_add.trans price.le)

end
end Gacs.Paper.Frontier.Cradle.Glass.Crown
