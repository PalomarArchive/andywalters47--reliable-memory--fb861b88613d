module

public import Ports.Filled
public import Sending24
public import Late24
public import Recentre24

/-! commonLatch on the joint tree, 24 Dec. **What a visible neighbour of a clear task sends.**
Clear twin of CLAUDE_1's `Thrust.sent`. The neighbour's band has either one hit island (then the wide guard is
recentred under that hit, and CLAUDE_1's four cases apply unchanged with the new centre) or none (then its band is
undamaged for the whole active window and `late_word_dry` gives the word at its capture). The mask is the
neighbour's own (`BandMask`); the receiver's columns are all alive, so no common mask is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {a d f t T v₀ : Time} {e : j.Task} {k : Bool} {scar : Fin 2 → ℕ}


/-- The mask of a colony beside a clear task: of the one hit island in its band (with the guard recentred under the
hit), or of the edge alone when its band is not hit during the active window. -/
def BandMask (e : j.Task) (o : ℤ) (scar : Fin 2 → ℕ) : Prop :=
  (∃ (c y : ℤ) (v₀ : Time), Twenty.guarded j.r j.h c e.a true ∧ hitAt j.s j.L j.h c e.a false y v₀ ∧
      |o-c| ≤ 2*(j.s.next.B:ℤ) ∧ Curtain.Broad j c v₀ scar o) ∨
    (scar 0 = 0 ∧ ∀ y v, Stage.reach j o y → Ten.active j.s.next.high e.a v → j.h y v ∉ j.L.L.bad)

theorem BandMask.zero (h : BandMask e o scar) : scar 0 = 0 := by
  rcases h with ⟨_,_,_,_,_,_,cov⟩|⟨zero,_⟩
  exacts [cov.1,zero]

/-- **Every colony beside a clear task has a mask.** -/
theorem band_mask (wide : Twenty.guarded j.r j.h e.x e.a true) (side : Ten.nearSide j.s.next.B e.x k o) :
    ∃ scar, BandMask e o scar := by
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  by_cases h : ∃ y v, Stage.reach j o y ∧ Ten.active j.s.next.high e.a v ∧ j.h y v ∈ j.L.L.bad
  · obtain ⟨y,v,band,act,bad⟩ := h
    have inside : y ∈ Ten.I j.s.next.B e.x true := by
      refine Ten.in_I.mpr ?_
      unfold Stage.reach at band
      cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
    obtain ⟨c,body,near⟩ := Curtain.centre_of band
    obtain ⟨wide',hit⟩ := Curtain.recentre wide ⟨inside,act,bad⟩ body
    obtain ⟨scar,all⟩ := Curtain.broad_mask wide' hit ![o,o+2*(j.s.next.B:ℤ),o+4*(j.s.next.B:ℤ)] (by
      intro m n ne
      rw [le_abs]
      fin_cases m <;> fin_cases n <;> simp at ne ⊢ <;> omega)
    exact ⟨scar,.inl ⟨c,y,v,wide',hit,near,all 0⟩⟩
  push Not at h
  exact ⟨fun _ => 0,.inr ⟨rfl,fun y v band act bad => h y v band act bad⟩⟩

/-- **The lanes of a neighbour of a clear task hold the codeword of the letter it displays**, off its own mask. -/
theorem sent_clear (first : FirstWord g j) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (mask : BandMask e o scar) (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (calm : j.clearBand o d T)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (cur : currentWord j.r j.h o f T) :
    Any.Solid (wordOf j o f) ∧ Any.Holds g j scar o T (wordOf j o f) ∧ WorkBand.rowHue j o T = WorkBand.rowHue j o f := by
  obtain ⟨row,c,cur',_,recent,ends⟩ := told_fresh_calm init wide calm side soon early room here gate
  have same : c = f := by
    rcases lt_trichotomy c f with h|h|h
    · exact (cur'.2 f h cur.1).elim
    · exact h
    exact (cur.2 c h cur'.1).elim
  subst same
  obtain ⟨one,half,nx⟩ := sizes j
  have open' := soon_open init soon
  have cap := cur.1.1
  have cT := cur.1.2.1
  have ea : e.a ≤ T := (Twenty.first j.r j.h e.event).1.trans open'.1.le
  have ev : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
  have dwell := MailTime.home_dwell g j e init
  have upper := Suffix23.upper init wide
  have ratio : 2*j.s.next.high ≤ 3*j.s.next.low := (limits j.s.next).2.2.2.2
  have warm := no_dawn cap
  have left : e.a+1000000000*halfRead j.s ≤ c+2*j.s.next.high := by
    rify at ea recent half one ⊢; linarith only [ea,recent,half,one]
  have start' : e.a+3*j.s.high < c+2*j.s.next.high := by
    rify at left half one ⊢; linarith only [left,half,one]
  have stopT : T+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h2 := open'.2
    rify at ev h2 nx half one ⊢; linarith only [ev,h2,nx,half,one]
  have fast : 32*T < 32*c+33*j.s.next.high := by
    by_contra! long
    obtain ⟨i,m,up⟩ := in_time (p:=besideWindow e wide side left stopT warm) init cap
      (j.arm_visible wide (side_near side) start' stopT) long
    exact ends rfl rfl rfl up
  have tight : e.a+1000000000000000000000000000000000000000*halfRead j.s ≤ c+j.s.next.high := by
    by_contra! long
    obtain ⟨i,m,up⟩ := in_dwell (p:=besideWindow e wide side left stopT warm) init cap
      (j.arm_visible wide (side_near side) start' stopT) (long.le.trans (add_le_add_left ea _))
    exact ends rfl rfl rfl up
  obtain ⟨V,hV⟩ : ∃ V, V+3*j.s.high = e.a+3*j.s.next.high := by
    refine ⟨_,tsub_add_cancel_of_le ?_⟩
    rify at one half nx ⊢; linarith only [one,half,nx,NNReal.coe_nonneg e.a]
  let q := besideWindow e wide side left hV.le warm
  have long : 32*c+33*j.s.next.high ≤ 32*V := by
    have s2 := soon.2
    have s2' : 16*T ≤ 16*e.u+j.s.next.low := by
      rify at s2 ⊢; linarith only [s2]
    rify at hV cT s2' dwell ev ratio one half nx ⊢
    linarith only [hV,cT,s2',dwell,ev,ratio,one,half,nx]
  obtain ⟨i,m,up⟩ := in_time (p:=q) init cap (j.arm_visible wide (side_near side) start' hV.le) long
  obtain ⟨s⟩ := Six.schedule up (WorkBand.Cycle.Shelter.room_big g j)
  have Ts : T < s.summit := by
    by_contra! low
    have A := s.above
    refine ends (q:=besideWindow e wide side left stopT warm) rfl rfl rfl (m:=s.summit)
      ⟨A.core,⟨A.date.1,low⟩,A.life,A.measured,A.start,A.young,A.summit,?_⟩
    obtain ⟨z,hz,safe⟩ := A.shield
    exact ⟨z,hz,safe.sub (n:=1000000000) (by decide) le_rfl (by
      have := stopT.trans hV.ge
      exact le_of_add_le_add_right this)⟩
  obtain ⟨cover,z,clean,code⟩ : Curtain.Covers q scar ∧ ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
    rcases mask with ⟨x',y,v₀,wide',hit,near',cov⟩|⟨zero,none⟩
    · have act := hit.2.1
      have cover : Curtain.Covers q scar := by
        refine cov.covers rfl ?_ ?_ near'
        · change v₀ ≤ e.a+3*j.s.next.high
          exact act.2
        change e.a+3*j.s.next.high < v₀+5*j.s.next.high
        have := act.1
        rify at this ⊢; linarith only [this]
      refine ⟨cover,?_⟩
      rcases lt_or_ge c v₀ with after|before
      · by_cases near'' : 4*v₀ ≤ 4*c+9*j.s.next.high
        swap
        · exact late_word init wide' hit near' cover s cap (not_le.mp near'') tight
        have lone : Any.Lone q y v₀ := Any.lone_beside wide' hit near' after near''
        obtain ⟨z,clean,_,code⟩ := lone.spelled init cover s cap
        exact ⟨z,clean,code⟩
      have qu : q.u ≤ e.a+2*j.s.next.high := cT.trans (open'.2.le.trans ev)
      by_cases previous : Any.Prior q
      · obtain ⟨u,z,link⟩ := Any.linkedPrior (e:=q) cap (s.above.date.1.trans s.above.date.2) previous
        exact prior_spelled init wide' hit near' cov link before qu
      exact first wide' hit near' cov cap before qu previous
    have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
    have cover : Curtain.Covers q scar := Curtain.covers_clean zero fun n b => by
      obtain ⟨X,w,hX,_⟩ := Curtain.hit_of q b
      have iX := Ten.in_I.mp (show X ∈ Ten.I j.s.next.B o false from hX.1)
      simp only [Bool.false_eq_true,ite_false] at iX
      refine none X w ?_ (show Ten.active j.s.next.high e.a w from hX.2.1) hX.2.2
      unfold Stage.reach
      omega
    have dry : ∀ d', e.a+3*j.s.next.high+3*j.s.high ≤ d'+5*j.s.next.high → j.clearBand q.y d' q.u := by
      intro d' hd z rz t lo' hi'
      have h1 : t ≤ c+3*j.s.high := hi'
      refine none z t rz ⟨?_,?_⟩
      · rify at hd lo' ⊢; linarith only [hd,lo']
      rify at h1 cT stopT ⊢; linarith only [h1,cT,stopT]
    exact ⟨cover,late_word_dry (a:=e.a) (v₀:=e.a+3*j.s.next.high) init le_rfl dry cover s cap tight⟩
  have protect := (Any.shield_of cover s cap).1
  have read : wordOf j o c = z := code.read clean
  rw [read]
  exact ⟨clean,protect.holds cover cap code clean ⟨cT,Ts⟩ fun i on => gate_low row here gate on,
    WorkBand.hue_kept (WorkBand.ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt s.above.core.inner.2) cap.1.2.2.1 row.1 s.above.life ⟨cT,Ts.le⟩⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.band_mask
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.sent_clear
