module

public import Ports.Filled
public import Ports.Passing

/-! CLAUDE_1, 24 December 2026. §§8.6, 19.5, 21.4. **The two rows beside each sample.** All samples but three have three properties. The strike is away
for a thousand blind spans before the sample. Both rows stood long before it. And the colony on the left is not at the end of its work. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
open Thrust (arc blindAges Ready)
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i l m : ℕ} {k : Bool} {o x : ℤ} {d t v₀ : Time} {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

/-- The strike is away from a sample and from a thousand blind spans before it. -/
def Away (j : Stage (Assembly.receiver.design g) g.val) (v₀ L H : Time) : Prop :=
  H+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ L-1001*arc j.s

/-- A ready colony on the left comes to the end of its work near the end of the sample. -/
def Crosses (e : j.Task) (L H : Time) : Prop :=
  ∃ o, Ten.nearSide j.s.next.B e.x false o ∧ (∀ t ∈ Set.Icc L H, Ready j o t) ∧
    j.s.compute-1000000000000000*j.s.Q ≤ heightAt j o 0 H ∧ heightAt j o 0 H < j.s.compute-1000000000000000*j.s.Q+2000000000000000*j.s.Q

theorem slot_bounds (j : Stage (Assembly.receiver.design g) g.val) (on : b < 32) (hm : m < 16) :
    256*blindAges j.s ≤ slotAge j.s b m ∧ 1000*(slotAge j.s b m+5000*j.s.Q) ≤ j.s.compute := by
  obtain ⟨sp,Q,bl,co,_,_⟩ := slot_sizes j
  have up : (16*b+m+1)*FiveEcho.spacing j.s ≤ 512*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have down : FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  unfold slotAge
  omega

/-- There is room before each sample. -/
theorem Plan.back (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) :
    e.u ≤ L b m-1001*arc j.s ∧ L b m-1001*arc j.s+1001*arc j.s = L b m := by
  have f := p.far on
  have h := (p.order on).1.trans (p.inside on hm).1
  have big : 1001*arc j.s ≤ L b m := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans (f.le.trans h))
  have eq : L b m-1001*arc j.s+1001*arc j.s = L b m := tsub_add_cancel_of_le big
  refine ⟨?_,eq⟩
  change e.u+1002*arc j.s < P b at f
  rify at f h eq ⊢
  linarith only [f,h,eq,NNReal.coe_nonneg (arc j.s)]

/-- The dates of two samples. -/
theorem Plan.spread (p : Plan e q P T L H) (hb : b < 32) (hm : m < 16) (hc : c < 32) (hl : l < 16) (lt : 16*b+m < 16*c+l) :
    H b m+(1002*arc j.s+40*j.s.high) < L c l := by
  obtain ⟨sp,Q,bl,co,_,_⟩ := slot_sizes j
  have x := (p.slots b hb m hm).2
  have y := (p.slots c hc l hl).1
  have step : (16*b+m+1)*FiveEcho.spacing j.s+FiveEcho.spacing j.s ≤ (16*c+l+1)*FiveEcho.spacing j.s := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have ages : slotAge j.s b m+4100*j.s.Q < slotAge j.s c l-4*j.s.Q := by unfold slotAge; omega
  exact slot_gap q.above x.lo.le (x.ordered y ages).le y.hi.le x.age.le y.age.ge (by unfold slotAge; omega)

/-- **The strike is near at most one sample.** -/
theorem Plan.one_near (p : Plan e q P T L H) (hb : b < 32) (hm : m < 16) (hc : c < 32) (hl : l < 16) (lt : 16*b+m < 16*c+l)
    (one : ¬Away j v₀ (L b m) (H b m)) (two : ¬Away j v₀ (L c l) (H c l)) : False := by
  have far := p.spread hb hm hc hl lt
  have back := (p.back hc hl).2
  unfold Away at one two
  push Not at one two
  have x := one.1
  have y := two.2
  rify at far back x y
  linarith only [far,back,x,y,NNReal.coe_nonneg (arc j.s),NNReal.coe_nonneg j.s.high]

theorem Plan.soonAt (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) :
    MailTime.soon g j e (L b m) ∧ MailTime.soon g j e (H b m) := by
  have s := p.soon on init wide
  have x := p.slots b on m hm
  have y := p.inside on hm
  exact ⟨⟨x.1.lo,(y.2.1.trans y.2.2).trans s.2⟩,⟨x.2.lo,y.2.2.trans s.2⟩⟩

/-- **The row of the task stands before the sample and through it**, in the first ages. -/
theorem Plan.own_row (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (off : Away j v₀ (L b m) (H b m)) :
    j.BodyStrip e.x (L b m-5000000000000000*halfRead j.s) (H b m) (j.s.Q/2) ∧ (∀ n < j.s.Q, heightAt j e.x n (H b m) ≤ j.s.compute) ∧
      (∀ n < j.s.Q, blindAges j.s ≤ heightAt j e.x n (L b m)) ∧ H b m ≤ L b m+1000000*halfRead j.s ∧ L b m+3000*j.s.high ≤ H b m := by
  obtain ⟨one,half,big,_⟩ := Thrust.arc_sizes j
  obtain ⟨_,Q,bl,_,_,cu⟩ := slot_sizes j
  obtain ⟨sb,sc⟩ := slot_bounds j on hm
  obtain ⟨ed,eq⟩ := p.back on hm
  have x := p.slots b on m hm
  have io := (p.inside on hm).2.1
  have pos : (0:Time) < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  generalize hd : L b m-1001*arc j.s = d at *
  have off' : H b m+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d := by unfold Away at off; rwa [hd] at off
  have big' : 5000000000000000*halfRead j.s ≤ L b m := by rify at big half one eq ⊢; linarith only [big,half,one,eq,NNReal.coe_nonneg d]
  generalize hs : L b m-5000000000000000*halfRead j.s = s
  have eqs : s+5000000000000000*halfRead j.s = L b m := by rw [← hs]; exact tsub_add_cancel_of_le big'
  have ds : d+100000000*j.s.high ≤ s := by rify at big half one eq eqs ⊢; linarith only [big,half,one,eq,eqs]
  have us : (completed e).window.u ≤ s := ed.trans (le_self_add.trans ds)
  have sL : s ≤ L b m := le_self_add.trans eqs.le
  have rows : ∀ u ∈ Set.Icc s (H b m), members j.r j.h e.x u := (q.above.calm (roomR j) us x.2.hi.le (no_risk hit ds off')).2
  have ip : q.pivot < j.s.Q := Nat.lt_of_succ_lt q.above.core.inner.2
  have mid : j.s.Q/2 < j.s.Q := by omega
  have band : j.clearBand e.x d (H b m) := by
    have v := (Thrust.soon_open init (p.soonAt on hm init wide).2).2.le
    intro z reach t lo hi
    refine undamaged near hit ?_ ?_ (hi.trans (add_le_add_left v _)) ?_
    · unfold Stage.reach at reach
      rw [Ten.in_I]
      simp only [ite_true]
      omega
    · refine ed.trans_lt (lo.trans ?_)
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) t
    rcases off' with h|h
    · left; rify at hi h pos ⊢; linarith only [hi,h,pos]
    right; rify at lo h pos ⊢; linarith only [lo,h,pos]
  have top : heightAt j e.x q.pivot (H b m) = slotAge j.s b m+4100*j.s.Q := x.2.age
  have bot : heightAt j e.x q.pivot (L b m) = slotAge j.s b m-4*j.s.Q := x.1.age
  have body : j.BodyStrip e.x s (H b m) (j.s.Q/2) := by
    refine Thrust.body_of_rows band ((add_le_add_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 100000000 by norm_num) (zero_le (a:=j.s.high))) _).trans ds)
      (sL.trans io) rows fun t ht => ?_
    have a := x.2.earlier t (us.trans ht.1) ht.2
    change heightAt j e.x q.pivot t < _ at a
    have := Thrust.even_row (rows t ⟨ht.1,ht.2.le⟩) mid ip
    change heightAt j e.x (j.s.Q/2) t+j.s.Q < j.s.U
    omega
  have late : EarlyStrip.margin j s ≤ L b m := by
    rw [← eqs]
    unfold EarlyStrip.margin
    refine add_le_add_right ?_ _
    rify at half one ⊢; linarith only [half,one]
  refine ⟨body,fun n hn => ?_,fun n hn => ?_,?_,?_⟩
  · have := Thrust.even_row (rows _ ⟨sL.trans io,le_rfl⟩) hn ip
    omega
  · have := Thrust.even_row (rows _ ⟨sL,io⟩) ip hn
    omega
  · have stop : Gap15.stopAt j.s+Gap15.shrinkAges*j.s.Q = j.s.U := by have := body.fund.fit; omega
    rw [show Gap15.shrinkAges = 10200000000 from rfl] at stop
    exact Thrust.brief_ages body ip late io le_rfl (by omega) (by omega)
  · by_contra! lt
    have h : H b m ≤ L b m+((1:ℕ):Time)*halfRead j.s := lt.le.trans (add_le_add_right (by
      rify at half one ⊢; linarith only [half,one]) _)
    have := Thrust.slow_ages body ip late io le_rfl h
    omega

/-- **The row of a ready colony on a side stands before the sample and through it.** -/
theorem Plan.beside_row (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (off : Away j v₀ (L b m) (H b m)) (side : Ten.nearSide j.s.next.B e.x k o)
    (ready : ∀ t ∈ Set.Icc (L b m) (H b m), Ready j o t) :
    ∃ s, s+6000000000000000*halfRead j.s ≤ L b m ∧ j.BodyStrip o s (H b m) (j.s.Q/2) := by
  obtain ⟨one,half,big,_⟩ := Thrust.arc_sizes j
  obtain ⟨ed,eq⟩ := p.back on hm
  have io := (p.inside on hm).2.1
  have Q1 := (stages j.s).1
  obtain ⟨sL,sH⟩ := p.soonAt on hm init wide
  have openL := Thrust.soon_open init sL
  have openH := Thrust.soon_open init sH
  generalize hd : L b m-1001*arc j.s = d at *
  have off' : H b m+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d := by unfold Away at off; rwa [hd] at off
  have band := Thrust.calm_of near hit k o d (H b m) side ed openH.2.le off'
  have bandL : j.clearBand o d (L b m) := fun z r t lo hi => band z r t lo (hi.trans (add_le_add_left io _))
  have r := ready (L b m) ⟨le_rfl,io⟩
  have nx := (Thrust.sizes j).2.2
  have stop : L b m+3*j.s.high ≤ e.a+3*j.s.next.high := by
    have h1 : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
    have h2 := openL.2
    rify at h1 h2 nx half one ⊢; linarith only [h1,h2,nx,half,one]
  have ea : e.a ≤ L b m := (Twenty.first j.r j.h e.event).1.trans openL.1.le
  obtain ⟨f,sup⟩ := Sender.word_current (x:=Nineteen.place j.s o 0) init wide side (fun a ha => j.arm_visible wide (Thrust.side_near side) ha stop) ea stop r.1
    ⟨sub_eq_iff_eq_add.mpr (j.cohort_resident r.1.cohort (show 0 < j.s.Q by omega)).2.2,(r.1.2.2 0 (show 0 < j.s.Q by omega)).2⟩ (r.2 0 (show 0 < j.s.Q by omega)) bandL (by
      rify at eq big half one ⊢; linarith only [eq,big,half,one])
  obtain ⟨s,ds,sl,body⟩ := Thrust.stood init bandL (by rify at eq ⊢; linarith only [eq,NNReal.coe_nonneg (arc j.s)]) r sup
  exact ⟨s,sl,Thrust.prolong body band ds (le_self_add.trans sl) io ready⟩

/-- **The end of the work of the left colony meets one sample on each side of the strike.** -/
theorem Plan.one_cross (p : Plan e q P T L H) (hb : b < 32) (hm : m < 16) (hc : c < 32) (hl : l < 16) (lt : 16*b+m < 16*c+l)
    (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀)
    (off : H c l+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ L b m-1001*arc j.s) (one : Crosses e (L b m) (H b m)) (two : Crosses e (L c l) (H c l)) : False := by
  obtain ⟨o,no,ro,o1,o2⟩ := one
  obtain ⟨r,nr,rr,r1,r2⟩ := two
  obtain ⟨u1,half,big,_⟩ := Thrust.arc_sizes j
  obtain ⟨_,Q,bl,_,_,cu⟩ := slot_sizes j
  obtain ⟨sb,sc⟩ := slot_bounds j hb hm
  obtain ⟨ed,eq⟩ := p.back hb hm
  have far := p.spread hb hm hc hl lt
  have i1 := (p.inside hb hm).2.1
  have i2 := (p.inside hc hl).2.1
  have order : H b m ≤ L c l := le_self_add.trans far.le
  have pr : j.s.process = j.s.compute+j.s.compute := rfl
  have a1 : Away j v₀ (L b m) (H b m) := by
    rcases off with h|h
    · exact .inl ((add_le_add_left (order.trans i2) _).trans h)
    exact .inr h
  have a2 : Away j v₀ (L c l) (H c l) := by
    rcases off with h|h
    · exact .inl h
    refine .inr (h.trans (tsub_le_tsub_right (i1.trans order) _))
  have w1 := p.own_row hb hm init wide near hit a1
  have w2 := p.own_row hc hl init wide near hit a2
  have sH := (p.soonAt hc hl init wide).2
  have eL : e.u ≤ L b m := (p.slots b hb m hm).1.lo.le
  refine Thrust.pass_once (a:=L b m) (b:=H b m) (t:=H b m) (u:=H c l) (T:=H c l) (x:=e.x) (side:=false) (d:=L b m-1001*arc j.s) (i:=0) (k:=0)
    (A:=j.s.compute-1000000000000000*j.s.Q) (W:=2000000000000000*j.s.Q) no nr
    (Thrust.calm_of near hit false o _ _ no ed (Thrust.soon_open init sH).2.le off) ?_ w1.2.2.2.2 le_rfl ?_ le_rfl ?_ ro (rr _ ⟨i2,le_rfl⟩)
    (w2.1.rows _ ⟨(tsub_le_self).trans i2,le_rfl⟩).cohort (by omega) (by omega) (by omega) (by omega) (by omega) ⟨o1,o2⟩ ⟨r1,r2⟩
  · rify at eq big half u1 ⊢; linarith only [eq,big,half,u1]
  · rify at far i2 ⊢; linarith only [far,i2,NNReal.coe_nonneg (arc j.s),NNReal.coe_nonneg j.s.high]
  have h := sH.2
  rify at h eL ⊢
  linarith only [h,eL]

/-- **Three samples are lost at most.** -/
theorem Plan.few_lost (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) :
    ∃ lost : Finset (ℕ × ℕ), lost.card ≤ 4 ∧ ∀ b < 32, ∀ m < 16, (b,m) ∉ lost → Away j v₀ (L b m) (H b m) ∧ ¬Crosses e (L b m) (H b m) := by
  let all := Finset.range 32 ×ˢ Finset.range 16
  let bad (n : Fin 3) (z : ℕ × ℕ) : Prop := match n with
    | 0 => ¬Away j v₀ (L z.1 z.2) (H z.1 z.2)
    | 1 => H z.1 z.2+20*j.s.high ≤ v₀ ∧ Crosses e (L z.1 z.2) (H z.1 z.2)
    | 2 => v₀+20*j.s.high ≤ L z.1 z.2-1001*arc j.s ∧ Crosses e (L z.1 z.2) (H z.1 z.2)
  have clash (n : Fin 3) (y z : ℕ × ℕ) (hy : y ∈ all) (hz : z ∈ all) (lt : 16*y.1+y.2 < 16*z.1+z.2) (by' : bad n y) (bz : bad n z) : False := by
    obtain ⟨y1,y2⟩ := Finset.mem_product.mp hy
    obtain ⟨z1,z2⟩ := Finset.mem_product.mp hz
    have y1 := Finset.mem_range.mp y1
    have y2 := Finset.mem_range.mp y2
    have z1 := Finset.mem_range.mp z1
    have z2 := Finset.mem_range.mp z2
    fin_cases n
    · exact p.one_near y1 y2 z1 z2 lt by' bz
    · exact p.one_cross y1 y2 z1 z2 lt init wide near hit (.inl bz.1) by'.2 bz.2
    · exact p.one_cross y1 y2 z1 z2 lt init wide near hit (.inr by'.1) by'.2 bz.2
  have card (n : Fin 3) : (all.filter (bad n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y hy z hz
    obtain ⟨ay,by'⟩ := Finset.mem_filter.mp hy
    obtain ⟨az,bz⟩ := Finset.mem_filter.mp hz
    rcases lt_trichotomy (16*y.1+y.2) (16*z.1+z.2) with h|h|h
    · exact (clash n y z ay az h by' bz).elim
    · obtain ⟨_,y2⟩ := Finset.mem_product.mp ay
      obtain ⟨_,z2⟩ := Finset.mem_product.mp az
      have y2 := Finset.mem_range.mp y2
      have z2 := Finset.mem_range.mp z2
      exact Prod.ext (by omega) (by omega)
    · exact (clash n z y az ay h bz by').elim
  refine ⟨all.filter (bad 0) ∪ (all.filter (bad 1) ∪ all.filter (bad 2)),?_,fun b hb m hm out => ?_⟩
  · have h1 := Finset.card_union_le (all.filter (bad 0)) (all.filter (bad 1) ∪ all.filter (bad 2))
    have h2 := Finset.card_union_le (all.filter (bad 1)) (all.filter (bad 2))
    have : (all.filter (bad 0)).card ≤ 1 := by convert card 0
    have : (all.filter (bad 1)).card ≤ 1 := by convert card 1
    have : (all.filter (bad 2)).card ≤ 1 := by convert card 2
    omega
  have here : (b,m) ∈ all := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb,Finset.mem_range.mpr hm⟩
  simp only [Finset.mem_union,not_or] at out
  obtain ⟨n0,n1,n2⟩ := out
  have away : Away j v₀ (L b m) (H b m) := by
    by_contra h
    exact n0 (Finset.mem_filter.mpr ⟨here,h⟩)
  refine ⟨away,fun cr => ?_⟩
  rcases away with h|h
  · exact n1 (Finset.mem_filter.mpr ⟨here,h,cr⟩)
  exact n2 (Finset.mem_filter.mpr ⟨here,h,cr⟩)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.own_row
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.beside_row
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.few_lost
