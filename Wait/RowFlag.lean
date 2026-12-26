module

public import Wait.Tags
public import Gacs.Paper.Frontier.RowVote

/-! CLAUDE_1, 23 December 2026. §§19.3–6, 20.2. If the strike falls on the middle pass, the idle quarter before the
first pass was undamaged. Its three votes and the tally gave one flag to the whole voted row. So the three
copies the first pass reads agree, and the side flags of passes 0 and 2 are the same. No assumption is left. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
open Loading.Adj Live.Parity.Height
open Live.Parity Deposit.Charge.Any Legal
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {i : ℕ} {s : Six.Schedule e} {lo hi t : Time} {pivot : ℕ}

/-- A window from inside the first recovery gap to the end of the first pass. -/
structure Before (s : Six.Schedule e) (lo : Time) : Prop where
  pass : Passage j e.y lo (s.cb 0) s.pivot 0
  early : Adj.Early j e.y lo
  start : lo ≤ s.ca 0
  below : ∀ i < j.s.Q, ∀ t ∈ Set.Icc lo (s.cb 0), heightAt j e.y i t < j.s.U-1

/-- A strike on the middle pass leaves everything up to the end of the first pass undamaged. -/
theorem early_dry (s : Six.Schedule e) (hit : risk e (s.ca 1) (s.cb 1)) :
    ∀ lo, ¬risk e lo (s.cb 0) := by
  rintro lo ⟨v,h₂,q,_⟩
  obtain ⟨u,h₁,_,p⟩ := hit
  have spread := Gate.distant s.above (s.compute 0).right (s.compute 1).left
    (gap j.s s.above.core.size (funded j) (by decide))
  have near := (abs_lt.mp (Twenty.brief j.r j.h e.guarded h₁ h₂)).2
  rw [← NNReal.coe_lt_coe] at spread
  rw [← NNReal.coe_le_coe] at p q
  push_cast at spread p q
  linarith only [near,spread,p,q,NNReal.coe_nonneg j.s.high]

theorem before (s : Six.Schedule e) (calm : ∀ lo, ¬risk e lo (s.cb 0)) : ∃ lo, Before s lo := by
  have room := funded j
  have z := s.above
  have big := z.core.size
  have size := (stages j.s).1
  obtain ⟨total,_⟩ := slotBudget (s:=j.s) room
  have long : slotLong j.s = 120*j.s.Q+347*j.s.Q := rfl
  have cap := (interval j.s 0 room).2.2.1
  have reset : resetAge j.s 0 = j.s.compute + 2*Eval.unit j.s := by simp [resetAge,Wave.origin]
  have open' : beginRound j.s 0 = j.s.compute + Eval.unit j.s - 2*j.s.Q := by simp [beginRound,Wave.origin]
  obtain ⟨_,inc,out⟩ := roundRange j.s 0 room
  have later : j.s.process + 4*j.s.Q ≤ j.s.growing := by
    have pos := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have paid : 4 ≤ j.s.plan.R * j.s.next.P :=
      le_trans (by omega : 4 ≤ j.s.plan.R) (Nat.le_mul_of_pos_right _ pos)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _
  obtain ⟨lo,left⟩ := z.pass room (n:=j.s.compute+60*j.s.Q) (Nat.le_add_right _ _) (by omega)
  have first := s.compute 0
  have start : lo < s.ca 0 := left.ordered first.left (by omega)
  have order := start.trans first.order
  have strip := (Gate.sound z room left first.right order (calm lo)).1
  have site : s.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have near (i : ℕ) (on : i < j.s.Q) (t : Time) (d : t ∈ Set.Icc lo (s.cb 0)) :
      heightAt j e.y i t ≤ heightAt j e.y s.pivot t + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows _ d).2.1 site i on (by omega) (by omega)
  have base (i : ℕ) (on : i < j.s.Q) : heightAt j e.y i lo ≤ j.s.compute+61*j.s.Q := by
    have := near i on lo ⟨le_rfl,order.le⟩
    rw [left.age] at this
    omega
  have time : lo + j.s.high ≤ s.cb 0 := by
    refine le_trans (add_le_add start.le ?_) (length s 0)
    exact le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)
  refine ⟨lo,⟨strip,room,time,fun {i} on => ?_⟩,fun i on => ?_,start.le,fun i on t d => ?_⟩
  · have := base i on
    omega
  · have := base i on
    change _ < j.s.compute + 120*j.s.Q
    omega
  have top : heightAt j e.y s.pivot t ≤ endRound j.s 0 := by
    rcases d.2.lt_or_eq with h|h
    · exact (first.right.earlier t (left.lo.le.trans d.1) h).le
    rw [h,first.right.age]
  have := near i on t d
  have wide : j.s.growing + 2 ≤ j.s.U := by
    change _ ≤ j.s.growing + 9*j.s.Q + 4*j.s.Q
    omega
  omega

namespace Before
variable (b : Before s lo)
include b

theorem warm (on : i < j.s.Q) (d : t ∈ Set.Icc lo (s.cb 0))
    (rise : j.s.compute + (localVisit j.s 0).gap ≤ heightAt j e.y i t) : EarlyStrip.margin j lo < t := by
  by_contra! near
  have lim := b.pass.drift (k:=2820) on le_rfl d.1 d.2 (by rw [Nat.cast_ofNat];exact near)
  have := b.early i on
  omega

/-- After the recovery gap the stored flags no longer move. -/
theorem fixed (on : i < j.s.Q) (d : Bool) : Adj.heldLate j e.y lo (s.cb 0) d i
    (((Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j e.y i) (s.cb 0))).latch.port d).adj) := by
  intro t date rise
  have warm := b.warm on date rise
  have run := b.pass.run on
  have keep := Crossing.localTrace (a:=Ribbon.receiver305 g) (j:=j) (o:=e.y) (i:=i)
    (fun a m => j.s.compute ≤ a ∧
      m.latch = (Crossing.memory (Ribbon.receiver305 g) j e.y i t).latch)
    (run.during date.1 date.2 le_rfl) (fun v h => b.below i on v ⟨date.1.trans h.1,h.2⟩)
    ⟨le_self_add.trans rise,rfl⟩ (by
      intro v w hv hw order auth _ ih
      have dv : v ∈ Set.Icc lo (s.cb 0) := ⟨date.1.trans hv.1,hv.2.le⟩
      have dw : w ∈ Set.Icc lo (s.cb 0) := ⟨date.1.trans hw.1,hw.2⟩
      refine ⟨ih.1.trans (b.pass.strip.monotone on (warm.le.trans hv.1) order.le hw.2),?_⟩
      exact (latch_step auth (run.live v dv) (run.live w dw) (b.below i on v dv) ih.1).trans ih.2)
  exact (congrArg (fun l : Latch => (l.port d).adj) keep.2).symm

/-- One value on the whole row, at every date the first pass can read. -/
theorem row (d : Bool) : ∃ value, ∀ i < j.s.Q, rowHeld j e.y lo (s.cb 0) d i value := by
  obtain ⟨l,m,r⟩ := Adj.locations (s:=j.s)
  exact ⟨_,Adj.votedRow (Ribbon.receiver305 g) j b.pass b.early
    ⟨_,_,_,b.fixed l d,b.fixed m d,b.fixed r d,rfl⟩⟩

end Before

/-- With no strike up to the end of the first pass the three copies agree. -/
theorem equal_of_calm (s : Six.Schedule e) (calm : ∀ lo, ¬risk e lo (s.cb 0)) : EqualTags e s := by
  intro x hx d
  obtain ⟨lo,b⟩ := before s calm
  obtain ⟨value,row⟩ := b.row d
  have each (i : ℕ) (on : i < j.s.Q) : x.vote.tagAt d i = value := by
    have la := x.run.launch i on
    have cap := (interval j.s 0 (funded j)).2.2.1
    have size := (stages j.s).1
    refine row i on (x.run.boot i) ⟨b.start.trans ?_,?_⟩ ?_ ?_
    · rw [← hx.2.1];exact le_self_add.trans la.warm.le
    · rw [← hx.2.2.1];exact la.ends
    · refine le_trans ?_ ((Nat.le_succ _).trans la.post.ge)
      unfold resetAge Wave.origin
      omega
    rw [la.post];omega
  obtain ⟨l,m,r⟩ := Adj.locations (s:=j.s)
  exact ⟨value,each _ l,each _ m,each _ r⟩

/-- **The three copies agree.** -/
theorem equal_tags (s : Six.Schedule e) (hit : risk e (s.ca 1) (s.cb 1)) : EqualTags e s :=
  equal_of_calm s (early_dry s hit)

/-- **The side flags are settled.** -/
theorem tags_stay (s : Six.Schedule e) : TagsStay e s := fun hit x y hx hy =>
  (equal_tags s hit).stay hit x y hx hy

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.tags_stay
