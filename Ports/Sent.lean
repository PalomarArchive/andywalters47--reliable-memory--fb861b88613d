module

public import Ports.Prior
public import Ports.Late
public import Gacs.Paper.Frontier.HueKept

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.2–3, 21.1. **What a visible neighbour sends**, wherever the strike falls: at a
sample date its lanes hold the codeword of exactly the letter it displays, off the common mask. One input is left: the
first word of a colony with no linked earlier capture, when the strike comes before that capture. -/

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

/-- The first word of a colony: a codeword off the common mask, although a strike came before its capture. -/
def FirstWord (g : Goal) (j : MachineStage g) : Prop :=
  ∀ {q : j.RecoveryWindow} {x y : ℤ} {a v₀ : Time} {scar : Fin 2 → ℕ}, Twenty.guarded j.r j.h x a true →
    hitAt j.s j.L j.h x a false y v₀ → |q.y-x| ≤ 2*(j.s.next.B:ℤ) → Curtain.Broad j x v₀ scar q.y →
    captures j.r j.h q.y q.u → v₀ ≤ q.u → q.u ≤ a+2*j.s.next.high → ¬Any.Prior q →
    ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q)

/-- **The lanes of a neighbour hold the codeword of the letter it displays**, off the common mask, and its row has the color it had at the capture. -/
theorem sent_dyed (first : FirstWord g j) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (start : e.u ≤ d) (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (cov : Curtain.Broad j e.x v₀ scar o) (cur : currentWord j.r j.h o f T) :
    Any.Solid (wordOf j o f) ∧ Any.Holds g j scar o T (wordOf j o f) ∧ WorkBand.rowHue j o T = WorkBand.rowHue j o f := by
  obtain ⟨row,c,cur',_,recent,ends⟩ := told_fresh init wide near ⟨y,hit⟩ side soon start off early room here gate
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
  have act := hit.2.1
  have cover : Curtain.Covers q scar := by
    refine cov.covers rfl ?_ ?_ (side_near side)
    · change v₀ ≤ e.a+3*j.s.next.high
      exact act.2
    change e.a+3*j.s.next.high < v₀+5*j.s.next.high
    have := act.1
    rify at this ⊢; linarith only [this]
  -- the word at the capture
  obtain ⟨z,clean,code⟩ : ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
    rcases lt_or_ge c v₀ with after|before
    · by_cases near' : 4*v₀ ≤ 4*c+9*j.s.next.high
      swap
      · exact late_word init wide hit (side_near side) cover s cap (not_le.mp near') tight
      have lone : Any.Lone q y v₀ := Any.lone_beside wide hit (side_near side) after near'
      obtain ⟨z,clean,_,code⟩ := lone.spelled init cover s cap
      exact ⟨z,clean,code⟩
    have qu : q.u ≤ e.a+2*j.s.next.high := cT.trans (open'.2.le.trans ev)
    by_cases previous : Any.Prior q
    · obtain ⟨u,z,link⟩ := Any.linkedPrior (e:=q) cap (s.above.date.1.trans s.above.date.2) previous
      exact prior_spelled init wide hit (side_near side) cov link before qu
    exact first wide hit (side_near side) cov cap before qu previous
  have protect := (Any.shield_of cover s cap).1
  have read : wordOf j o c = z := code.read clean
  rw [read]
  exact ⟨clean,protect.holds cover cap code clean ⟨cT,Ts⟩ fun i on => gate_low row here gate on,
    WorkBand.hue_kept (WorkBand.ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt s.above.core.inner.2) cap.1.2.2.1 row.1 s.above.life ⟨cT,Ts.le⟩⟩

/-- **The lanes of a neighbour hold the codeword of the letter it displays**, off the common mask. -/
theorem sent (first : FirstWord g j) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (start : e.u ≤ d) (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (cov : Curtain.Broad j e.x v₀ scar o) (cur : currentWord j.r j.h o f T) :
    Any.Solid (wordOf j o f) ∧ Any.Holds g j scar o T (wordOf j o f) := by
  have h := sent_dyed first init wide near hit side soon start off early room here gate cov cur
  exact ⟨h.1,h.2.1⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.sent
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.sent_dyed
