module

public import Wait.Beside

/-! CLAUDE_1, 22 December 2026. §15.4 → §17.5. After one strike on a full row
the colony is swept 60 million dwells later, if the row was at least ten
thousand ages before its cut. No recovery statement is used. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T o' : Time}
    {i k n m : ℕ}

theorem small_cone (s : Level) : 1600*s.high ≤ (↑(10000:ℕ):Time)*(s.low/4) := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
    NNReal.coe_natCast] at ratio ⊢
  norm_num
  linarith only [ratio,NNReal.coe_nonneg s.low]

/-- Near every site there is a member which the strike did not reach. -/
theorem survivor (e : j.Pending) (band : j.protectedBand e.y e.a o' e.v)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (rows : ∀ w ∈ Set.Icc a b, members j.r j.h e.y w)
    (ages : ∀ w ∈ Set.Icc a b, ∀ k < j.s.Q, (stateRow j.r j.h e.y w k).age.val+10001 < j.s.U)
    (bt : b ≤ t) (cost : t ≤ b+1600*j.s.high) (tv : t ≤ e.v) (site : n < j.s.Q) :
    ∃ k < j.s.Q, belonging j.A e.y (pitch j e.y k) t ∧ k ≤ n+100000 ∧ n ≤ k+100000 := by
  have big := stockWidth j
  have at' : a ≤ t := (le_self_add.trans warm).trans bt
  have use (i : ℕ) (room : Stage.inside j.s i 10000)
      (clean : j.cleanStrip e.y i 10000 a t) : belonging j.A e.y (pitch j e.y i) t := by
    have cone := j.reserve_cone (o:=e.y) (m:=0) (n:=10000) (Sprout.funds j)
      (by rwa [Nat.zero_add]) warm
      (fun w h => ⟨rows w h,fun k near => by
        have on := Nat.lt_of_succ_lt (Stage.around.inner (by rwa [Nat.zero_add] : Stage.inside j.s i (0+10000)) near).2
        have := ages w h k on
        omega⟩) (by rwa [Nat.zero_add]) bt (cost.trans (add_le_add_right (small_cone j.s) _))
    have self : Stage.around i 0 i := ⟨le_rfl,le_rfl⟩
    have base : a ≤ b := le_self_add.trans warm
    have on : i < j.s.Q := by unfold Stage.inside at room; omega
    have run : MemberRun j.A (pitch j e.y i) b t :=
      ⟨j.ground,bt,fun w g => (cone _ ⟨base.trans g.1,g.2⟩).1.life i self,
        fun w g => clean i (self.weaken (Nat.zero_le _)) w ⟨base.trans g.1,g.2⟩⟩
    have eq := run.fixed (j.table (Sprout.funds j))
    have mem : (atCell j.A ⟨pitch j e.y i,t⟩).kind = .member := run.live t ⟨bt,le_rfl⟩
    refine ⟨((Twelve.placed _ _ (j.data (pitch j e.y i) t).core.property).1 mem).symm.trans ?_,mem⟩
    have res : index (atCell j.A ⟨pitch j e.y i,b⟩).toHead = (i:ℤ) :=
      (rows b ⟨base,le_rfl⟩).1.2 i on
    have now : index (atCell j.A ⟨pitch j e.y i,t⟩).toHead = (i:ℤ) := eq.trans res
    change pitch j e.y i-index (atCell j.A ⟨pitch j e.y i,t⟩).toHead*j.s.B = e.y
    rw [now]
    unfold Cradle.Splice.pitch Nineteen.place
    ring
  have pick (k l : ℕ) (hk : Stage.inside j.s k 10000) (hl : Stage.inside j.s l 10000)
      (gap : k+20030 ≤ l) : belonging j.A e.y (pitch j e.y k) t ∨
        belonging j.A e.y (pitch j e.y l) t := by
    by_cases good : j.cleanStrip e.y k 10000 a t
    · exact .inl (use k hk good)
    right
    apply use l hl
    unfold cleanStrip at good
    push Not at good
    obtain ⟨p,hp,r,hr,bad⟩ := good
    intro q hq s hs
    have pon := Nat.lt_of_succ_lt (Stage.around.inner hk hp).2
    have qon := Nat.lt_of_succ_lt (Stage.around.inner hl hq).2
    exact e.two_tests band pon qon (by unfold Stage.around at hp hq; omega)
      (oa.trans hr.1) (hr.2.trans tv) (oa.trans hs.1) (hs.2.trans tv) bad
  by_cases left : n+60000 < j.s.Q
  · rcases pick (n+11000) (n+40000) (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega) with h|h
    · exact ⟨n+11000,by omega,h,by omega⟩
    · exact ⟨n+40000,by omega,h,by omega⟩
  rcases pick (n-40000) (n-11000) (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega) with h|h
  · exact ⟨n-40000,by omega,h,by omega⟩
  · exact ⟨n-11000,by omega,h,by omega⟩

/-- Swept 60 million dwells after the strike, up to any later date covered by candidates. -/
theorem swept_soon (e : j.Pending) (band : j.protectedBand e.y e.a o' e.v)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (rows : ∀ w ∈ Set.Icc a b, members j.r j.h e.y w)
    (ages : ∀ w ∈ Set.Icc a b, ∀ k < j.s.Q, (stateRow j.r j.h e.y w k).age.val+10001 < j.s.U)
    (bu : b ≤ u) (close : u ≤ b+36*j.s.high) (dry : j.clearBand e.y u E)
    (link : linkedDates j.r j.h e.y c E) (cu : c ≤ u) (Ev : E ≤ e.v)
    (far : u+3*halfRead j.s ≤ E) :
    Spent (g:=g) j e.y (u+60000000*j.s.high) E := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  obtain ⟨z,_,zb,bz,cand⟩ := link (u+12*j.s.high+(halfRead j.s+halfRead j.s))
    ⟨cu.trans (le_self_add.trans le_self_add),by
      rify at far wide pos ⊢; linarith only [far,wide,pos]⟩
  rw [two_halves] at bz
  have early : u+12*j.s.high ≤ z := (lt_of_add_lt_add_right bz).le
  have later := swept_from dry early cand.2.2 link (cu.trans (le_self_add.trans early)) le_rfl
  intro v date y base
  rcases le_total (z+57031*j.s.high) v with h|h
  · exact later v ⟨h,date.2⟩ y base
  obtain ⟨n,site,rfl⟩ := Cradle.Splice.writer base
  obtain ⟨k,on,mem,near⟩ := survivor (t:=u+12*j.s.high) e band oa warm rows ages
    (bu.trans le_self_add) (by rify at close pos ⊢; linarith only [close,pos])
    ((by rify at far wide pos ⊢; linarith only [far,wide,pos] : u+12*j.s.high ≤ E).trans Ev) site
  refine stray_at dry le_rfl site on mem near ?_ ?_ date.2 base
  · have := date.1
    rify at this pos ⊢; linarith only [this,pos]
  rify at h zb wide pos ⊢; linarith only [h,zb,wide,pos]

/-- The passage tools start 60 million dwells after such a strike. -/
theorem Strip.soon (init : j.startBirth) (e : j.Pending)
    (band : j.protectedBand e.y e.a o' e.v)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (rows : ∀ w ∈ Set.Icc a b, members j.r j.h e.y w)
    (ages : ∀ w ∈ Set.Icc a b, ∀ k < j.s.Q, (stateRow j.r j.h e.y w k).age.val+10001 < j.s.U)
    (bu : b ≤ u) (close : u ≤ b+36*j.s.high) (dry : j.clearBand e.y u E)
    (link : linkedDates j.r j.h e.y c E) (cu : c ≤ u) (Ev : E ≤ e.v)
    (far : u+3*halfRead j.s ≤ E) (last : cohort j.r j.h e.y E) :
    Strip j e.y u (u+60000000*j.s.high) E := by
  refine ⟨init,dry,?_,swept_soon e band oa warm rows ages bu close dry link cu Ev far,last⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.soon
