module

public import Cont.Rootfirst

/-! **The whole growth window of a sender.** As `first_root`, up to any date at which the end cell of the row is not past `stopAt`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15
open Gacs.Paper.Frontier Gacs.Paper.Frontier.WorkBand
open Stage Stage.Ballot Stage.Pending
open scoped Classical ENNReal
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {pivot : ℕ}

/-- **The end cell of a flagged row is ready from its first growth wish up to its last growth age.** -/
theorem root_window (b : Stretch j o lo hi pivot) (k : Bool)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing k = true) :
    ∃ c v, EarlyStrip.margin j lo < c ∧ c < v ∧ v ≤ c+j.s.high ∧ c ≤ hi ∧
      (∀ q, lo ≤ q → q < c → heightAt j o (endIx j.s k) q ≤ growAt j.s) ∧
      (∀ q, c ≤ q → q ≤ hi → growAt j.s < heightAt j o (endIx j.s k) q) ∧
      ∀ e, c+j.s.high ≤ e → e ≤ hi → heightAt j o (endIx j.s k) e ≤ stopAt j.s →
      (∀ q, lo+2*j.s.high ≤ q → q < v → (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).wish k ≠ .growth k) ∧
      (∀ q, v ≤ q → q ≤ e → Ready (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)) k) ∧
      ∀ q, c ≤ q → q ≤ e → ∀ d, Control.Follows (seenAt j o (endIx j.s k) q) d →
        d.kind = .member ∧ d.wish k = .growth k := by
  obtain ⟨on,on',en⟩ := end_on j.s k
  have nb := end_near j o k
  have size := (stages j.s).1
  have room := b.room
  have fund := (Gap15.affordable room).fit
  have mg := Ballot.margin j.s room
  have cp := (stages j.s).2.2.1
  have lh : lo ≤ hi := le_self_add.trans b.time
  have top : stopAt j.s < heightAt j o (endIx j.s k) hi := by
    have pv : pivot < j.s.Q := Nat.lt_of_succ_lt b.strip.inside.2
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows hi ⟨lh,le_rfl⟩).2.1 on pivot
      pv (by omega) (by omega)
    have late : ¬j.belowAt o pivot hi := b.late
    unfold belowAt at late
    change (stateRow j.r j.h o hi pivot).age.val ≤ (stateRow j.r j.h o hi (endIx j.s k)).age.val+j.s.Q at dist
    change stopAt j.s < (stateRow j.r j.h o hi (endIx j.s k)).age.val
    have : shrinkAges = 10200000000 := rfl
    have e := fund.2.2
    rw [this] at e
    omega
  have low := b.small on
  have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  let P := fun z : j.L.S => (j.r.state z).age.val ≤ growAt j.s
  have p0 : P (j.h (Nineteen.place j.s o (endIx j.s k)) lo) := by
    change heightAt j o (endIx j.s k) lo ≤ growAt j.s
    omega
  have p1 : ¬P (j.h (Nineteen.place j.s o (endIx j.s k)) hi) := by
    change ¬heightAt j o (endIx j.s k) hi ≤ growAt j.s
    omega
  obtain ⟨c,lc,ch,_,out,before⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite lh p0 p1
  have up : growAt j.s < heightAt j o (endIx j.s k) c := not_le.mp out
  have warm : EarlyStrip.margin j lo < c := b.heated on lc.le ch (by omega)
  have wm : lo+2820*j.s.high < c := warm
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have three : lo+3*j.M.P.upper ≤ c :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 2820) zero_le)) wm.le
  have near : heightAt j o (endIx j.s k) c ≤ growAt j.s+4 := by
    have hc : j.s.high ≤ c := by
      refine le_trans ?_ (le_add_self.trans warm.le)
      exact le_mul_of_one_le_left zero_le (by norm_num)
    obtain ⟨a,e⟩ := exists_add_of_le hc
    have la : lo ≤ a := by
      have w : lo+2820*j.s.high < j.s.high+a := e ▸ warm
      by_contra! h
      have : j.s.high+a ≤ lo+2820*j.s.high :=
        add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) h.le |>.trans (add_comm _ _).le
      exact absurd w (not_lt.mpr this)
    have ac : a < c := by rw [e]; exact lt_add_of_pos_left _ pos
    have old : heightAt j o (endIx j.s k) a ≤ growAt j.s := before a la ac
    have d := b.drift (k:=1) on la ac.le ch (by rw [e,Nat.cast_one,one_mul,add_comm])
    omega
  have ages : ∀ q, c ≤ q → q ≤ hi → growAt j.s < heightAt j o (endIx j.s k) q := fun q cq qh =>
    up.trans_le (b.strip.monotone on warm.le cq qh)
  -- the first own switch after c
  have ch1 : c+j.s.high ≤ hi := by
    by_contra! short
    have d := b.drift (k:=1) on lc.le ch le_rfl (by rw [Nat.cast_one,one_mul]; exact short.le)
    have : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
    have := fund.2.2
    have : shrinkAges = 10200000000 := rfl
    omega
  have upx : Fourteen.up j.M j.h (Nineteen.place j.s o (endIx j.s k)) (c+j.s.high) := fun u uq h =>
    ((b.strip.rows u ⟨lc.le.trans (le_of_add_le_add_right h),uq.trans ch1⟩).2.2 _ on).1
  have ob : Fourteen.observed j.M j.h (Nineteen.place j.s o (endIx j.s k)) (c+j.s.high) := fun v vq h =>
    b.strip.safe _ on _ ⟨lc.le.trans (le_of_add_le_add_right h.le),vq.trans ch1⟩
  obtain ⟨v',v1,v2,sv'⟩ := Fourteen.last_switch j.ground.tests upx ob le_add_self
  have cv' : c < v' := lt_of_add_lt_add_right v2
  obtain ⟨v,cv,vv,sv,const⟩ := after j.ground.regular.right j.ground.regular.finite cv' sv'
  have vh : v ≤ c+j.s.high := vv.trans v1
  refine ⟨c,v,warm,cv,vh,ch,fun q l u => before q l u,ages,fun e one stop low' => ?_⟩
  have all : ∀ q, c ≤ q → q ≤ e →
      growAt j.s < (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).age.val ∧
      (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).age.val ≤ stopAt j.s ∧
      (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).growing k = true := by
    intro q cq qe
    have a1 := ages q cq (qe.trans stop)
    have a2 : heightAt j o (endIx j.s k) q ≤ stopAt j.s := (b.strip.monotone on (warm.le.trans cq) qe stop).trans low'
    have a1' : growAt j.s < Ballot.ageAt j (Nineteen.place j.s o (endIx j.s k)) q := a1
    exact ⟨a1,a2,flags q ⟨lc.le.trans cq,qe.trans stop⟩ _ on (by omega)⟩
  have wr : ∀ t, v ≤ t → t ≤ e → switch j.h (Nineteen.place j.s o (endIx j.s k)) t →
      Written (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)) k := by
    intro t vt te sw
    have ct := cv.trans_le vt
    obtain ⟨u,ul,ut,short,held,_,_,f⟩ := strip_call b.strip on ((le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) three).trans ct.le) (te.trans stop) sw
    have same : j.h (Nineteen.place j.s o (endIx j.s k)) (max u c) = j.h (Nineteen.place j.s o (endIx j.s k)) u :=
      held _ (le_max_left _ _) (max_lt ut ct)
    obtain ⟨a1,a2,a3⟩ := all (max u c) (le_max_right _ _) ((max_lt ut ct).le.trans te)
    rw [same] at a1 a2 a3
    have lu : lo+2*j.M.P.upper ≤ u := by
      have h := (three.trans ct.le).trans_lt short
      rw [show lo+3*j.M.P.upper = lo+2*j.M.P.upper+j.M.P.upper by ring] at h
      exact (lt_of_add_lt_add_right h).le
    exact (strip_word b.strip k on on' en nb lu (ut.le.trans (te.trans stop)) a1 a2 a3 f _).2
  refine ⟨fun q lq qv w => ?_,fun q vq qm => ?_,fun q cq qm d f => ?_⟩
  · -- the last switch up to q reads an age at most growAt
    have qh : q ≤ hi := (qv.le.trans vh).trans ch1
    have two : lo+j.M.P.upper+j.M.P.upper ≤ q := by rw [add_assoc,← two_mul]; exact lq
    have upx : Fourteen.up j.M j.h (Nineteen.place j.s o (endIx j.s k)) q := fun u uq h =>
      ((b.strip.rows u ⟨le_self_add.trans (le_of_add_le_add_right (two.trans h)),uq.trans qh⟩).2.2 _ on).1
    have ob : Fourteen.observed j.M j.h (Nineteen.place j.s o (endIx j.s k)) q := fun v vq h =>
      b.strip.safe _ on _ ⟨le_self_add.trans (le_of_add_le_add_right (two.trans h.le)),vq.trans qh⟩
    obtain ⟨w₁,wq,qw,sw⟩ := Fourteen.last_switch j.ground.tests upx ob (le_add_self.trans two)
    have lw : lo+j.M.P.upper < w₁ := lt_of_add_lt_add_right (two.trans_lt qw)
    -- take the latest switch up to q: all words up to q are free of the wish
    have free : ∀ t, lo+j.M.P.upper ≤ t → t ≤ q → switch j.h (Nineteen.place j.s o (endIx j.s k)) t →
        (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t))).wish k ≠ .growth k := by
      intro t lt tq st bad
      obtain ⟨u,ul,ut,short,held,row,_,f⟩ := strip_call b.strip on lt (tq.trans qh) st
      have tc : t ≤ c := by
        by_contra! h
        rcases st with z|⟨r,⟨w₂,w3,all₂⟩,ne⟩
        · rw [z] at h; exact absurd h (not_lt.mpr zero_le)
        · obtain ⟨r₁,x1,x2⟩ := exists_between (max_lt w3 h)
          have e1 := all₂ r₁ ((le_max_left _ _).trans_lt x1) x2
          have e2 := const r₁ ((le_max_right _ _).trans x1.le) (x2.trans (tq.trans_lt qv))
          exact ne ((const t h.le (tq.trans_lt qv)).trans (e2.symm.trans e1))
      have a0 : heightAt j o (endIx j.s k) u ≤ growAt j.s := before u ul.le (ut.trans_le tc)
      have nv : (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)).2.kind ≠ .vac := by
        have := ((b.strip.rows t ⟨le_self_add.trans lt,tq.trans qh⟩).2.2 _ on).2
        have m : (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)).2.kind = .member := this
        rw [m]; exact fun h => Kind.noConfusion h
      have a1 := wish_age f nv (actor_growth bad)
      exact absurd a1 (not_lt.mpr a0)
    by_contra
    obtain ⟨b₁,wb,bq,sb,nb₁,_⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite
      (P := fun z => (Control.actor (j.cell z)).wish k ≠ .growth k) wq (free w₁ lw.le wq sw) (fun h => h w)
    exact nb₁ (free b₁ (lw.trans wb).le bq sb)
  · obtain ⟨a1,a2,a3⟩ := all q (cv.le.trans vq) qm
    have row := b.strip.rows q ⟨lc.le.trans (cv.le.trans vq),qm.trans stop⟩
    have mem : (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)).2.kind = .member := (row.2.2 _ on).2
    have w : Written (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)) k := by
      by_contra no
      obtain ⟨b₁,vb,bq,sb,nb₁,_⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite
        (P := fun z => Written (j.cell z) k) vq (wr v le_rfl (vh.trans one) sv) no
      exact nb₁ (wr b₁ vb.le (bq.trans qm) sb)
    exact w.ready (by rw [mem]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) a1 a2 a3
  · obtain ⟨a1,a2,a3⟩ := all q cq qm
    obtain ⟨kd,w⟩ := strip_word b.strip k on on' en nb ((le_trans (by gcongr; norm_num) three).trans cq) (qm.trans stop) a1 a2 a3 f true
    exact ⟨kd,w.raw⟩

end
end Gacs.Paper.SteadyBirth
