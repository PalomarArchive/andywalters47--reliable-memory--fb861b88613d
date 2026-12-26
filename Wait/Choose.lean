module

public import Wait.Alike
public import Vote.Terminal

/-! CLAUDE_1, 23 December 2026. §§19.6–11, 20. A strike leaves two undamaged passes with one input, except
when it falls on the middle pass. Then passes 0 and 2 still read the same three words, and only the
voted side tags remain to be compared. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u w z : Time} {a b c d : Time}
open Legal Live.Parity

theorem risk_sub (ac : a ≤ c) (db : d ≤ b) (h : risk e c d) : risk e a b := by
  obtain ⟨w,hit,top,low⟩ := h
  exact ⟨w,hit,top.trans (add_le_add_left db _),ac.trans low⟩

theorem record_at (s : Six.Schedule e) (dry : ¬risk e (s.ca r) (s.cb r)) :
    ∃ p : Record e r, fitsSix e s r p := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have band := s.compute r
  obtain ⟨strip,_,clear⟩ := Gate.sound s.above room band.left band.right band.order dry
  obtain ⟨passage,edge⟩ := Interval.launch (o:=e.y) room s.above.core
    band.left.age band.right.age band.order strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=e.y) passage edge
  exact ⟨⟨⟨s.pivot,s.above.core,s.ca r,s.cb r,
    ⟨band.left.lo.le,band.order,band.right.hi.le.trans s.above.date.2⟩,
    band.left.age,band.right.age,p,cut,clear⟩⟩,rfl,rfl,rfl,dry⟩

theorem step_before (s : Six.Schedule e) (lt : r < k) : s.cb r < s.ca k :=
  (s.compute r).right.ordered (s.compute k).left (by
    have := gap j.s s.above.core.size
      ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)) lt
    omega)

/-- Either two neighbouring passes are undamaged together with the time between them, or the strike is on
the middle pass. -/
theorem where_struck (s : Six.Schedule e) :
    ¬risk e (s.ca 0) (s.cb 1) ∨ ¬risk e (s.ca 1) (s.cb 2) ∨ risk e (s.ca 1) (s.cb 1) := by
  by_contra! bad
  obtain ⟨⟨x,hx,xt,xl⟩,⟨y,hy,yt,yl⟩,no⟩ := bad
  have near := abs_lt.mp (Twenty.brief j.r j.h e.guarded hx hy)
  have wide := (s.compute 1).order
  by_cases low : s.ca 1 ≤ x+60000000*j.s.high
  · exact no ⟨x,hx,xt,low⟩
  refine no ⟨y,hy,?_,yl⟩
  push Not at low
  have near' := near.1
  rw [← NNReal.coe_lt_coe] at wide low
  rw [← NNReal.coe_le_coe]
  push_cast at wide low near' ⊢
  linarith only [near',wide,low,NNReal.coe_nonneg j.s.high]

/-- What is still asked of the side tags: a strike on the middle pass does not change the vote of the three
stored copies from pass 0 to pass 2. -/
def TagsStay (e : j.RecoveryWindow) (s : Six.Schedule e) : Prop :=
  risk e (s.ca 1) (s.cb 1) → ∀ (x : Record e 0) (y : Record e 2),
    fitsSix e s 0 x → fitsSix e s 2 y → y.vote.pin = x.vote.pin

/-- **Two undamaged passes with one input.** -/
theorem one_input (s : Six.Schedule e) (tags : TagsStay e s) :
    ∃ (m k : Fin 3) (z₀ : Record e k), fitsSix e s k z₀ ∧
      ∀ r, r ≠ m → ∃ p : Record e r, fitsSix e s r p ∧ p.vote.arg = z₀.vote.arg := by
  rcases where_struck s with calm|calm|hit
  · have d0 : ¬risk e (s.ca 0) (s.cb 0) := fun h => calm (risk_sub le_rfl
      ((step_before s (by decide : (0:Fin 3) < 1)).le.trans (s.compute 1).order.le) h)
    have d1 : ¬risk e (s.ca 1) (s.cb 1) := fun h => calm (risk_sub
      ((s.compute 0).order.le.trans (step_before s (by decide : (0:Fin 3) < 1)).le) le_rfl h)
    obtain ⟨x,hx⟩ := record_at s d0
    obtain ⟨y,hy⟩ := record_at s d1
    refine ⟨2,0,x,hx,fun r ne => ?_⟩
    have : r = 0 ∨ r = 1 := by revert ne; revert r; decide
    rcases this with rfl|rfl
    · exact ⟨x,hx,rfl⟩
    exact ⟨y,hy,calm_arg hx hy (by decide) calm⟩
  · have d1 : ¬risk e (s.ca 1) (s.cb 1) := fun h => calm (risk_sub le_rfl
      ((step_before s (by decide : (1:Fin 3) < 2)).le.trans (s.compute 2).order.le) h)
    have d2 : ¬risk e (s.ca 2) (s.cb 2) := fun h => calm (risk_sub
      ((s.compute 1).order.le.trans (step_before s (by decide : (1:Fin 3) < 2)).le) le_rfl h)
    obtain ⟨x,hx⟩ := record_at s d1
    obtain ⟨y,hy⟩ := record_at s d2
    refine ⟨0,1,x,hx,fun r ne => ?_⟩
    have : r = 1 ∨ r = 2 := by revert ne; revert r; decide
    rcases this with rfl|rfl
    · exact ⟨x,hx,rfl⟩
    exact ⟨y,hy,calm_arg hx hy (by decide) calm⟩
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have d0 : ¬risk e (s.ca 0) (s.cb 0) := fun h =>
    Shelter.single s.above room (s.compute 0) (s.compute 1) (by decide) h hit
  have d2 : ¬risk e (s.ca 2) (s.cb 2) := fun h =>
    Shelter.single s.above room (s.compute 1) (s.compute 2) (by decide) hit h
  obtain ⟨x,hx⟩ := record_at s d0
  obtain ⟨y,hy⟩ := record_at s d2
  refine ⟨1,0,x,hx,fun r ne => ?_⟩
  have : r = 0 ∨ r = 2 := by revert ne; revert r; decide
  rcases this with rfl|rfl
  · exact ⟨x,hx,rfl⟩
  exact ⟨y,hy,first_arg hx hy (tags hit x y hx hy)⟩

/-- Every undamaged pass of a repeated read has the old letter as its home. -/
theorem reads_every (init : j.startBirth) {p : j.Pending} {u v : Time} {q : j.RecoveryWindow}
    (h : Cradle.Glass.Thrust.Reread p u z w v q) :
    ∃ s : Six.Schedule q, ∀ r, ∀ f : Record q r, fitsSix q s r f → f.vote.arg.center = p.readAt u := by
  have old := h.pair.repeated.old
  have cap : captures j.r j.h q.y q.u := by rw [h.place,h.first];exact old.1.1
  have uz : q.u ≤ z := by rw [h.first];exact h.pair.repeated.past.le
  have zv : z ≤ q.v := by rw [h.last];exact h.pair.repeated.step.le
  have soon : z ≤ q.u+2*j.s.next.high := by rw [h.first];exact old.1.2.2.1
  obtain ⟨s,top⟩ := plan init cap uz zv (by rw [h.place];exact h.pair.high)
    (by rw [h.place];exact h.pair.repeated.late)
  refine ⟨s,fun r f ok => ?_⟩
  have case : Born q s := by
    intro late prior
    have strike := late
    unfold NotEarly at strike
    push Not at strike
    obtain ⟨t,⟨after,y,hit⟩,limit⟩ := strike
    have wet : Struck q y t := ⟨after,limit.trans (add_le_add_left
      (((s.compute 0).right.hi.le.trans top).trans soon) _),hit⟩
    exact born init wet s cap late prior
  have eq : fromRow j.r j.h q.y q.u = p.readAt u := by
    rw [h.place,h.first]; exact Nineteen.raw_at j.r j.h j.gridline old.1.1
  exact (vote_center ok cap (home init cap s top soon case f ok) (eq ▸ h.pair.repeated.active)).trans eq

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.one_input
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.reads_every
