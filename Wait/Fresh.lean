module

public import Wait.Turn

/-! CLAUDE_1, 22 December 2026. §17.5. After a cold date a row that is warm again has
just crossed the low threshold. Either enough time is left for a settled candidate, or the
crossing site is still low at the end. The same two lemmas serve before and after a strike. -/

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
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s E : Time}
    {i k n m : ℕ}

theorem Strip.enter (f : Strip j o d w E) (price : w+20000000000*j.s.high ≤ p)
    (cold : ¬fullHeat j o ⌈p⌉₊) (late : p+1 ≤ a) (done : a ≤ E) (last : fullHeat j o a) :
    ∃ u i, p ≤ u ∧ u ≤ a ∧ Dusk.Bulk j.s i ∧
      8*posAge j (pitch j o i) u ≤ j.s.Q+8000000 ∧ ∀ t ∈ Set.Icc u a, fullHeat j o t := by
  let P (n : ℕ) := p ≤ (n:Time) ∧ ¬fullHeat j o n
  let m := Nat.findGreatest P ⌊a⌋₊
  have ready : P ⌈p⌉₊ := ⟨Nat.le_ceil _,cold⟩
  have cap : (⌈p⌉₊:Time) ≤ a := (Nat.ceil_lt_add_one zero_le).le.trans late
  have prev : P m := Nat.findGreatest_spec (P:=P) (Nat.le_floor cap) ready
  have lt : m < ⌊a⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    exact prev.2 (eq.symm ▸ (grid j o a).mp last)
  let u := (m:Time)+1
  have ua : u ≤ a := by
    have fit := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊a⌋₊ from lt)
    rw [Nat.cast_succ] at fit
    exact fit.trans (Nat.floor_le zero_le)
  have early : p ≤ u := prev.1.trans le_self_add
  have all (t : Time) (date : t ∈ Set.Icc u a) : fullHeat j o t := by
    apply (grid j o t).mpr
    by_contra no
    have mt : m+1 ≤ ⌊t⌋₊ := Nat.le_floor (by rw [Nat.cast_succ];exact date.1)
    have found : P ⌊t⌋₊ := ⟨prev.1.trans (Nat.cast_le.mpr (Nat.le_of_succ_le mt)),no⟩
    exact (Nat.not_succ_le_self m) (mt.trans (Nat.le_findGreatest (Nat.floor_mono date.2) found))
  have missing := prev.2
  unfold fullHeat at missing
  push Not at missing
  obtain ⟨i,inside,lost⟩ := missing
  have first := all u ⟨le_rfl,ua⟩ i inside
  have width : u ≤ (m:Time)+Pace.block j := add_le_add_right (Pace.unitBlock j) _
  obtain ⟨mem,_,mono,step⟩ := Span.localRate f.dry f.warm f.spent f.row (bulk inside)
    (price.trans early) (ua.trans done) first.1 first.2
    m u le_self_add (ua.trans done) width le_self_add width
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) m := fun h => lost ⟨mem,h⟩
  have high := first.2
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j o i) m) (j.s.U-posAge j (pitch j o i) m) at low
  change j.s.Q ≤ 8*min (posAge j (pitch j o i) u) (j.s.U-posAge j (pitch j o i) u) at high
  exact ⟨u,i,early,ua,inside,by omega,all⟩

/-- A low site and a long enough warm stretch give a settled candidate. -/
theorem Glow.settles (f : Glow j o d w E u a) (inside : Dusk.Bulk j.s i)
    (low : 7*posAge j (pitch j o i) u ≤ j.s.Q) :
    ∃ p, u ≤ p ∧ p ≤ a ∧ candidate j.r j.h o p ∧ patient j.r j.h o p := by
  obtain ⟨r,ur,ra,short,row⟩ := f.held
  have wide := Debit.broadWidth j
  have dates (s) (h : s ∈ Set.Icc r (r+900000000001*j.s.high)) : s ∈ Set.Icc u a :=
    ⟨ur.trans h.1,h.2.trans ra⟩
  have young (s) (h : s ∈ Set.Icc r (r+900000000001*j.s.high)) :
      5*posAge j (pitch j o i) s ≤ j.s.Q := by
    have near : s ≤ u+((1000000000:ℕ):Time)*Pace.block j := by
      have last := h.2
      have pos := Damage.positive j.s
      unfold Pace.block
      push_cast
      rify at last short pos ⊢
      linarith only [last,short,pos]
    have up := (f.toStrip.climb f.early inside 1000000000 (dates s h).1 ((dates s h).2.trans f.done)
      (fun t d => f.warmAt t ⟨d.1,d.2.le.trans (dates s h).2⟩ i inside)
      (f.warmAt u ⟨le_rfl,le_self_add.trans f.room⟩ i inside) near).2.2
    omega
  have after : u ≤ r+900000000001*j.s.high := ur.trans le_self_add
  obtain ⟨p,range,entry,full⟩ := Dusk.found row
    (fun s h _ on => (f.warmAt s (dates s h) _ on).2) (bulk inside).site young
    (f.toStrip.reserve (f.early.trans after) (ra.trans f.done))
  exact ⟨p,ur.trans range.1,range.2.trans ra,entry,full⟩

/-- Cold at p and warm at a: a settled candidate in between, or a site that is still low. -/
theorem Strip.fresh (f : Strip j o d w E) (price : w+20000000000*j.s.high ≤ p)
    (cold : ¬fullHeat j o ⌈p⌉₊) (late : p+1 ≤ a) (done : a ≤ E) (last : fullHeat j o a) :
    (∃ v, p ≤ v ∧ v ≤ a ∧ candidate j.r j.h o v ∧ patient j.r j.h o v) ∨
    ∃ i, Dusk.Bulk j.s i ∧ 8*posAge j (pitch j o i) a ≤ j.s.Q+10000000000000000 := by
  obtain ⟨u,i,pu,ua,inside,low,all⟩ := f.enter price cold late done last
  have wide := Debit.broadWidth j
  rcases le_total (u+100000000000000000*j.s.high) a with long|short
  · have glow : Glow j o d w E u a := ⟨f,price.trans pu,all,long,done⟩
    obtain ⟨v,uv,va,entry,full⟩ := glow.settles inside (by omega)
    exact .inl ⟨v,pu.trans uv,va,entry,full⟩
  refine .inr ⟨i,inside,?_⟩
  have near : a ≤ u+((1000000000:ℕ):Time)*Pace.block j := by
    have pos := Damage.positive j.s
    unfold Pace.block
    push_cast
    rify at short pos ⊢
    linarith only [short,pos]
  have up := (f.climb (price.trans pu) inside 1000000000 ua done
    (fun t d => all t ⟨d.1,d.2.le⟩ i inside) (all u ⟨le_rfl,ua⟩ i inside) near).2.2
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.fresh
