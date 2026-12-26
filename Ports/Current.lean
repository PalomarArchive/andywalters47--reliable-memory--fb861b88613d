module

public import Ports.Renew
public import Ports.Latest

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5, 20.2. **The word of a visible neighbour is up to date**: at every date at
which its row is whole, passes the age gate, and has been clear of strikes for a while, its latest capture is supported.
Any one strike may have come earlier, at any time in that row's life. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Sender
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.QuietFlag FlagOwner
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Thrust Splice Cradle.Splice Damage
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b c d t : Time}

/-- One cell of a whole row passing the age gate: the row is well past its cut and not near the next one. -/
theorem gate_far (row : members j.r j.h o t) (here : belonging j.A o x t)
    (gate : Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true) : Far j o t ∧ hot j o t := by
  have wide := Debit.broadWidth j
  obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot here
  simp only [Uniform.Live.safe,decide_eq_true_eq] at gate
  have big : 10000000000000 ≤ j.s.plan.K :=
    (by decide : 10000000000000 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have cover : 10000000000000*j.s.Q ≤ Uniform.Live.margin j.s := Nat.mul_le_mul_right _ big
  have total : j.s.process ≤ j.s.U := by unfold Level.U Level.stop Level.growing; omega
  have all (i : ℕ) (oni : i < j.s.Q) : 9000000000000*j.s.Q ≤ posAge j (pitch j o i) t ∧
      posAge j (pitch j o i) t+9000000000000*j.s.Q ≤ j.s.U := by
    have one := pitch_distance (n:=j.s.Q) row.2.1 on _ oni (by omega) (by omega)
    have two := pitch_distance (n:=j.s.Q) row.2.1 oni _ on (by omega) (by omega)
    change posAge j (pitch j o i) t ≤ posAge j (pitch j o k) t+_ at one
    change posAge j (pitch j o k) t ≤ posAge j (pitch j o i) t+_ at two
    have low : Uniform.Live.margin j.s ≤ posAge j (pitch j o k) t := by
      exact gate.1.le
    have high : posAge j (pitch j o k) t+Uniform.Live.margin j.s ≤ j.s.process := by
      exact gate.2
    omega
  refine ⟨fun i ink => ?_,fun i oni => ?_⟩
  · have := all i (Onset.bulk ink).site
    refine ⟨row_mem row.cohort (Onset.bulk ink).site,?_,?_⟩
    · unfold Pace.threshold
      change _ ≤ min (posAge j (pitch j o i) t) (j.s.U-posAge j (pitch j o i) t)
      omega
    omega
  have := all i oni
  change _ ≤ min (posAge j (pitch j o i) t) (j.s.U-posAge j (pitch j o i) t)
  omega

/-- The latest capture up to t. -/
theorem newest (cap : captures j.r j.h o c) (ct : c ≤ t) :
    ∃ f, c ≤ f ∧ f ≤ t ∧ captures j.r j.h o f ∧ ∀ v, f < v → v ≤ t → ¬captures j.r j.h o v := by
  let P (n : ℕ) := captures j.r j.h o n
  obtain ⟨n,rfl⟩ := grid_candidate j.r j.h o j.gridline cap.1
  have top : n ≤ ⌊t⌋₊ := Nat.le_floor ct
  refine ⟨Nat.findGreatest P ⌊t⌋₊,Nat.cast_le.mpr (Nat.le_findGreatest top cap),
    (Nat.cast_le.mpr (Nat.findGreatest_le _)).trans (Nat.floor_le zero_le),
    Nat.findGreatest_spec (P:=P) top cap,fun v lo hi got => ?_⟩
  obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline got.1
  exact lo.not_ge (Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor hi) got))

/-- The word, the lead of its period, and the fact that the period has not ended yet. -/
theorem word_fresh {e : j.Task} {k : Bool} (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x k o)
    (guard : ∀ a, e.a+3*j.s.high < a+2*j.s.next.high → j.protectedBand o e.a a t)
    (ea : e.a ≤ t) (stop : t+3*j.s.high ≤ e.a+3*j.s.next.high)
    (row : members j.r j.h o t) (here : belonging j.A o x t)
    (gate : Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true)
    (calm : j.clearBand o d t) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ t) :
    ∃ c, Nineteen.supported j.r j.h o c t ∧ (∀ v, c < v → v ≤ t → ¬captures j.r j.h o v) ∧ 2*j.s.high < c ∧
      t+10000000000*halfRead j.s ≤ c+2*j.s.next.high ∧
      ∀ {q : j.RecoveryWindow} {i m}, q.y = o → q.v = t → q.u = c → WorkBand.Cycle.Shelter.Ascent q i m → False := by
  obtain ⟨one,half,next⟩ := sizes j
  obtain ⟨far,heat⟩ := gate_far row here gate
  obtain ⟨X,b,owner⟩ := latest (g:=g) (j:=j) here
  have ripe := ageOwner calm (by rify at room one ⊢; linarith only [room,one]) owner here gate
  have cost : 50*length j.s = 500000000000000000000*halfRead j.s := by unfold length; rw [←mul_assoc]; norm_num
  -- the band: as far back as the guard allows
  obtain ⟨a,ha,base⟩ : ∃ a, e.a+3*j.s.high < a+2*j.s.next.high ∧ (a = 0 ∨ a+2*j.s.next.high ≤ t+4*j.s.high) := by
    refine ⟨e.a+4*j.s.high-2*j.s.next.high,?_,?_⟩
    · refine lt_of_lt_of_le ?_ (tsub_le_iff_right.mp le_rfl)
      rify at one ⊢; linarith only [one]
    rcases le_total (e.a+4*j.s.high) (2*j.s.next.high) with h|h
    · exact .inl (tsub_eq_zero_of_le h)
    right
    rw [tsub_add_cancel_of_le h]
    exact add_le_add_left ea _
  have band := guard a ha
  have at' : a ≤ t := by
    rcases base with h|h
    · rw [h]; exact zero_le
    rify at h next half one ⊢; linarith only [h,next,half,one]
  -- it is enough to have a recent capture and no later end of a period
  have finish {c : Time} (bc : b ≤ c) (ct : c ≤ t) (got : captures j.r j.h o c)
      (recent : t+10000000000*halfRead j.s ≤ c+2*j.s.next.high)
      (ends : ∀ {q : j.RecoveryWindow} {i m}, q.y = o → q.v = t → c ≤ q.u → WorkBand.Cycle.Shelter.Ascent q i m →
        ∃ c', q.u < c' ∧ c' ≤ q.v ∧ captures j.r j.h q.y c') : ∃ c, Nineteen.supported j.r j.h o c t ∧
          (∀ v, c < v → v ≤ t → ¬captures j.r j.h o v) ∧ 2*j.s.high < c ∧
          t+10000000000*halfRead j.s ≤ c+2*j.s.next.high ∧
          ∀ {q : j.RecoveryWindow} {i m}, q.y = o → q.v = t → q.u = c → WorkBand.Cycle.Shelter.Ascent q i m → False := by
    obtain ⟨f,cf,ft,cap,last⟩ := newest got ct
    have warm : 2*j.s.high < f := by
      by_contra! early
      obtain ⟨z,off⟩ := one_place (guard 0 (by
        rify at early recent cf ea next half one ⊢; linarith only [early,recent,cf,ea,next,half,one]))
      have := no_first_row init off cap.1.2.2 ft
      rify at early this half one; linarith only [early,this,half,one]
    have left : e.a+1000000000*halfRead j.s ≤ f+2*j.s.next.high := by
      rify at ea recent cf half one ⊢; linarith only [ea,recent,cf,half,one]
    rcases WorkBand.Cycle.Shelter.word_stays e init wide near left stop warm cap ft (by
      rify at recent cf half one ⊢; linarith only [recent,cf,half,one]) with h|⟨i,m,up⟩
    · refine ⟨f,h,last,warm,recent.trans (add_le_add_left cf _),fun {q i m} yo vt cu up => ?_⟩
      obtain ⟨c',lo,hi,more⟩ := ends yo vt (cu ▸ cf) up
      exact last c' (cu ▸ lo) (vt ▸ hi) (yo ▸ more)
    obtain ⟨c',lo,hi,more⟩ := ends (q:=WorkBand.Cycle.Shelter.besideWindow e wide near left stop warm) rfl rfl cf up
    exact absurd more (last c' lo hi)
  rcases j.split_band band at' with dry|⟨p,d',ap,_,pd,dp,before,post⟩
  · obtain ⟨c,bc,ct,got,recent⟩ := base_clear init dry base owner row.cohort ripe
    refine finish bc ct got (by rify at recent next half one ⊢; linarith only [recent,next,half,one]) ?_
    intro q i m yo vt cu up
    subst yo vt
    have rise := long_rise up
    refine dry_end init dry owner row.cohort far (bc.trans cu) ?_ ?_ up
    · rcases base with h|h
      · rw [h]; rify at rise half one ⊢; linarith only [rise,half,one,NNReal.coe_nonneg q.u]
      rify at h recent cu rise next half one ⊢; linarith only [h,recent,cu,rise,next,half,one]
    rify at recent cu rise half one ⊢; linarith only [recent,cu,rise,half,one]
  by_cases dry : j.clearBand o a t
  · obtain ⟨c,bc,ct,got,recent⟩ := base_clear init dry base owner row.cohort ripe
    refine finish bc ct got (by rify at recent next half one ⊢; linarith only [recent,next,half,one]) ?_
    intro q i m yo vt cu up
    subst yo vt
    have rise := long_rise up
    refine dry_end init dry owner row.cohort far (bc.trans cu) ?_ ?_ up
    · rcases base with h|h
      · rw [h]; rify at rise half one ⊢; linarith only [rise,half,one,NNReal.coe_nonneg q.u]
      rify at h recent cu rise next half one ⊢; linarith only [h,recent,cu,rise,next,half,one]
    rify at recent cu rise half one ⊢; linarith only [recent,cu,rise,half,one]
  -- one strike, before the clear stretch
  have hit := dry
  unfold Stage.clearBand at hit
  push Not at hit
  obtain ⟨Z,loc,s,lo,hi,bad⟩ := hit
  have sd : s+3*j.s.high ≤ d := by
    by_contra! h
    exact calm Z loc s h hi bad
  have ps : p ≤ s+3*j.s.high := by
    rcases before with h|h
    · rw [h]; exact lo.le
    by_contra! k
    exact h Z loc s lo (by rify at k one ⊢; linarith only [k,one]) bad
  have long : d'+12000000000*halfRead j.s ≤ t := by
    rify at dp ps sd room one ⊢; linarith only [dp,ps,sd,room,one]
  obtain ⟨z,off⟩ := one_place band
  obtain ⟨c,bc,ct,got,recent⟩ := base_struck init off base before post ap pd dp owner row.cohort far ripe long
  have recent' : t+10000000000*halfRead j.s ≤ c+2*j.s.next.high := by
    rcases recent with h|⟨h,_⟩
    · rify at h next half one ⊢; linarith only [h,next,half,one]
    exact h
  refine finish bc ct got recent' ?_
  intro q i m yo vt cu up
  subst yo vt
  have rise := long_rise up
  have am : a+50*length j.s ≤ m := by
    rw [cost]
    rcases base with h|h
    · rw [h]; rify at rise half one ⊢; linarith only [rise,half,one,NNReal.coe_nonneg q.u]
    rify at h recent' cu rise next half one ⊢; linarith only [h,recent',cu,rise,next,half,one]
  have close : q.v ≤ q.u+j.s.next.high+1000000000*halfRead j.s ∨
      (q.v+10000000000000000000000*halfRead j.s ≤ d'+j.s.next.high ∧
        ∃ E, cohort j.r j.h q.y E ∧ E ≤ p ∧ p ≤ E+12000000000*halfRead j.s) := by
    rcases recent with h|⟨_,h⟩
    · left; rify at h cu half one ⊢; linarith only [h,cu,half,one]
    exact .inr h
  by_cases after : d'+3000*halfRead j.s ≤ m
  · refine dry_end init post owner row.cohort far (bc.trans cu) after ?_ up
    rcases close with h|⟨h,_⟩
    · rify at h rise half one ⊢; linarith only [h,rise,half,one]
    rify at h after half one ⊢; linarith only [h,after,half,one]
  have clean : j.clearBand q.y a p := before.resolve_left (fun h => after (by
    rw [cost] at am
    rify at am dp h half one ⊢; linarith only [am,dp,h,half,one]))
  exact struck_end ⟨init,band,⟨loc,lo,hi,bad⟩,clean,post,pd,dp,owner,row.cohort,far,heat,long⟩ (bc.trans cu) am close up

theorem word_current {e : j.Task} {k : Bool} (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x k o)
    (guard : ∀ a, e.a+3*j.s.high < a+2*j.s.next.high → j.protectedBand o e.a a t)
    (ea : e.a ≤ t) (stop : t+3*j.s.high ≤ e.a+3*j.s.next.high)
    (row : members j.r j.h o t) (here : belonging j.A o x t)
    (gate : Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true)
    (calm : j.clearBand o d t) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ t) :
    ∃ c, Nineteen.supported j.r j.h o c t := by
  obtain ⟨c,h,_⟩ := word_fresh init wide near guard ea stop row here gate calm room
  exact ⟨c,h⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Sender
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Sender.word_current
