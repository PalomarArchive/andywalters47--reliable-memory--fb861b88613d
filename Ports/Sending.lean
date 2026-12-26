module

public import Ports.Lone
public import Ports.InTime
public import Ports.Told

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.3, 21.1. What a visible neighbour has in its lanes at a sample date, for a
strike after the capture of its latest word: the codeword of exactly the letter which it displays, off one mask which
is the same for all dates and for both sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity

/-- Off the mask, the utility lanes of the colony `o` hold the codeword of `z` at the date `t`. -/
def Holds (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (scar : Fin 2 → ℕ) (o : ℤ) (t : Time) (z : j.U.S) : Prop :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val → ∀ l : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
    Serving.plane j o t (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box Slot.util (laneAt j.s p)) =
      Ribbon.canonical (Ribbon.receiver305 g).scale z p l

theorem Shield.holds {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow} {s : Six.Schedule e}
    {scar : Fin 2 → ℕ} {z : j.U.S} {t : Time} (protect : Shield e s scar) (cov : Curtain.Covers e scar)
    (cap : captures j.r j.h e.y e.u)
    (code : Spells g j scar z (oldAt e)) (clean : Solid z) (date : t ∈ Set.Ico e.u s.summit)
    (late : ∀ i < j.s.Q, heightAt j e.y i t+1 < j.s.process) : Holds g j scar e.y t z := by
  intro p away l
  refine protect.stands cap code clean p away l date (late _ ?_)
  have site := ((shield_of cov s cap).2 p away l).1
  have eq : posAt j.s (Ribbon.receiver305 g).degree p l = Caller.offset j.s p l :=
    congrArg (· * p.val + l.val) (Height.width j.s (Ribbon.receiver305 g).scale)
  rw [eq]
  unfold Stage.inside at site
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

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
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a d f t T v₀ : Time} {e : j.Task} {k : Bool} {scar : Fin 2 → ℕ}

theorem no_dawn (cap : captures j.r j.h o t) : 2*j.s.high < t := by
  by_contra! brief
  have edge : t ≤ 0 + 2*(atLevel (Assembly.receiver.design g).base j.n).high := by simpa only [zero_add] using brief
  have row := (cap.2.1 0 zero_le edge).1
  let i := Nineteen.place j.s o 0
  have q := row.2.2 0 (show 0 < j.s.Q from lt_of_lt_of_le (by decide) (stages j.s).1)
  have h : j.present i 0 := q.1
  have first := dormant_zero h
  have m : (j.data i 0).kind = .member := q.2
  exact Kind.noConfusion (first.1.symm.trans m)

/-- The longest window which one guard supports at a colony. -/
def fullWindow (guard : Twenty.guarded j.r j.h o a false) : j.RecoveryWindow where
  y := o
  a := a
  u := a+1000000000*halfRead j.s-2*j.s.next.high
  v := a+3*j.s.next.high-3*j.s.high
  guarded := guard
  early t h := by
    have span := (repair_time j).2
    have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    have left : a+1000000000*halfRead j.s ≤ a+1000000000*halfRead j.s-2*j.s.next.high+2*j.s.next.high := le_tsub_add
    rify at left h span ⊢; linarith only [left,h,span,pos]
  past _ t h := by
    have span := (repair_time j).1
    have left : a+1000000000*halfRead j.s ≤ a+1000000000*halfRead j.s-2*j.s.next.high+2*j.s.next.high := le_tsub_add
    rify at left h span ⊢; linarith only [left,h,span]
  stop := by
    obtain ⟨one,half,next⟩ := sizes j
    refine (tsub_add_cancel_of_le ?_).le
    rify at one half next ⊢; linarith only [one,half,next,NNReal.coe_nonneg a]
  after_start cap := no_dawn cap

/-- A mask of a window serves each shorter window of the same colony. -/
theorem _root_.Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.Covers.mono {p q : j.RecoveryWindow}
    (cov : Curtain.Covers p scar) (y : q.y = p.y) (left : p.u ≤ q.u) (right : q.v ≤ p.v) : Curtain.Covers q scar := by
  refine ⟨cov.1,fun n away hn bit hb => ?_⟩
  obtain ⟨site,safe⟩ := cov.2 n away hn bit hb
  exact ⟨site,fun l near t date => y ▸ safe l near t ⟨left.trans date.1,date.2.trans right⟩⟩

/-- The age gate of one cell bounds all ages of a whole row. -/
theorem gate_low (row : members j.r j.h o t) (here : belonging j.A o x t)
    (gate : Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true) {i : ℕ} (oni : i < j.s.Q) :
    WorkBand.heightAt j o i t+1 < j.s.process := by
  have wide := Debit.broadWidth j
  obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot here
  simp only [Uniform.Live.safe,decide_eq_true_eq] at gate
  have big : 10000000000000 ≤ j.s.plan.K :=
    (by decide : 10000000000000 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have cover : 10000000000000*j.s.Q ≤ Uniform.Live.margin j.s := Nat.mul_le_mul_right _ big
  have one := pitch_distance (n:=j.s.Q) row.2.1 on _ oni (by omega) (by omega)
  change WorkBand.heightAt j o i t ≤ posAge j (pitch j o k) t+_ at one
  have high : posAge j (pitch j o k) t+Uniform.Live.margin j.s ≤ j.s.process := gate.2
  omega

/-- The latest word of a neighbour which passes the gate, and its period, which has not ended. -/
theorem told_fresh (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (start : e.u ≤ d) (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true) :
    members j.r j.h o T ∧ ∃ f, currentWord j.r j.h o f T ∧ j.paints (decoded j.r j.h o T) (wordOf j o f) ∧
      T+10000000000*halfRead j.s ≤ f+2*j.s.next.high ∧
      ∀ {q : j.RecoveryWindow} {i m}, q.y = o → q.v = T → q.u = f → Ascent q i m → False := by
  have open' := soon_open init soon
  have calm := calm_of near hit k o d T side start open'.2.le off
  obtain ⟨one,half,nx⟩ := sizes j
  obtain ⟨row,_⟩ := told init wide near hit side soon start off early room here gate
  have stop : T+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h1 : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
    have h2 := open'.2
    rify at h1 h2 nx half one ⊢; linarith only [h1,h2,nx,half,one]
  have ea : e.a ≤ T := (Twenty.first j.r j.h e.event).1.trans open'.1.le
  obtain ⟨c,sup,last,_,recent,ends⟩ := Sender.word_fresh init wide side
    (fun a ha => j.arm_visible wide (side_near side) ha stop) ea stop row here gate calm room
  obtain ⟨f,cf,cur,eq⟩ := Sender.shown_word init wide side open' sup
  have same : f = c := le_antisymm (le_of_not_gt fun h => last f h cur.1.2.1 cur.1.1) cf
  subst same
  exact ⟨row,f,cur,eq,recent,ends⟩

/-- **The lanes of a neighbour hold the codeword of the letter it displays**, off a mask chosen in advance, if the
strike comes after the capture of that letter. -/
theorem sent_after (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (last : v₀ ≤ e.v+3*j.s.high)
    (side : Ten.nearSide j.s.next.B e.x k o) (soon : MailTime.soon g j e T)
    (start : e.u ≤ d) (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)
    (early : e.u+12000000000*halfRead j.s ≤ T) (room : d+100*j.s.high+12000000000*halfRead j.s ≤ T)
    (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (cov : Curtain.Covers (fullWindow (MailTime.Floor.guardSide g j e wide side)) scar)
    (cur : currentWord j.r j.h o f T) (after : f < v₀) :
    Any.Solid (wordOf j o f) ∧ Any.Holds g j scar o T (wordOf j o f) := by
  obtain ⟨row,c,cur',_,recent,ends⟩ := told_fresh init wide near hit side soon start off early room here gate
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
  -- the sample comes less than 33/32 of a period after the capture
  have stopT : T+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h2 := open'.2
    rify at ev h2 nx half one ⊢; linarith only [ev,h2,nx,half,one]
  have fast : 32*T < 32*c+33*j.s.next.high := by
    by_contra! long
    obtain ⟨i,m,up⟩ := in_time (p:=besideWindow e wide side left stopT warm) init cap
      (j.arm_visible wide (side_near side) start' stopT) long
    exact ends rfl rfl rfl up
  -- the whole period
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
  obtain ⟨y,hy⟩ := hit
  have lone : Any.Lone q y v₀ := by
    refine Any.lone_beside wide hy (side_near side) after ?_
    have up := open'.1
    change 4*v₀ ≤ 4*c+9*j.s.next.high
    rify at last upper up fast one half nx ⊢; linarith only [last,upper,up,fast,one,half,nx]
  have cover : Curtain.Covers q scar := by
    refine cov.mono rfl ?_ ?_
    · change _-_ ≤ c
      exact tsub_le_iff_right.mpr left
    change V ≤ _-_
    rw [←hV,add_tsub_cancel_right]
  obtain ⟨z,clean,protect,code⟩ := lone.spelled init cover s cap
  have read : wordOf j o c = z := code.read clean
  rw [read]
  exact ⟨clean,protect.holds cover cap code clean ⟨cT,Ts⟩ fun i on => gate_low row here gate on⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.sent_after
