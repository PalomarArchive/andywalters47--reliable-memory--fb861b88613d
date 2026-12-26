module

public import Ports.Fair
public import Ports.Mail

/-! CLAUDE_1, 24 December 2026. §§8, 18-21. **The mail from its two facts at one cell and the filling of the gaps.** The strike spoils at most one of the
512 samples. In every other sample the row of the task is whole and even. A ready colony on a side then stands at the end of a line of cells, which is
complete if the gap is filled, and the sample is a word. Without a sender it is blank. -/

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
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i l m : ℕ} {k mine : Bool} {o x : ℤ} {t : Time} {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

theorem Plan.fair (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) (dry : ¬risk (completed e).window (L b m-3000*j.s.high) (H b m)) :
    Fair e q (slotAge j.s b m) (L b m) (H b m) := by
  obtain ⟨sp,Q,bl,co,_,_⟩ := slot_sizes j
  have up : (16*b+m+1)*FiveEcho.spacing j.s ≤ 512*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have down : FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(p.slots b on m hm).1,(p.slots b on m hm).2,⟨down,by unfold slotAge; omega⟩,?_,dry⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
    ((p.warm on).trans ((p.order on).1.trans (p.inside on hm).1))

/-- **The strike comes near at most one sample.** -/
theorem Plan.one_strike (p : Plan e q P T L H) (hb : b < 32) (hm : m < 16) (hc : c < 32) (hl : l < 16) (lt : 16*b+m < 16*c+l)
    (one : risk (completed e).window (L b m-3000*j.s.high) (H b m)) (two : risk (completed e).window (L c l-3000*j.s.high) (H c l)) : False := by
  obtain ⟨sp,Q,bl,co,_,_⟩ := slot_sizes j
  have x := (p.slots b hb m hm).2
  have y := (p.slots c hc l hl).1
  have step : (16*b+m+1)*FiveEcho.spacing j.s+FiveEcho.spacing j.s ≤ (16*c+l+1)*FiveEcho.spacing j.s := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have ages : slotAge j.s b m+4100*j.s.Q < slotAge j.s c l-4*j.s.Q := by unfold slotAge; omega
  have gap := slot_gap q.above x.lo.le (x.ordered y ages).le y.hi.le x.age.le y.age.ge (by unfold slotAge; omega)
  obtain ⟨v,hv,v1,_⟩ := one
  obtain ⟨w,hw,_,w2⟩ := two
  have near := (abs_lt.mp (Twenty.brief j.r j.h (completed e).window.guarded hw hv)).2
  obtain ⟨o1,half,big,_⟩ := Thrust.arc_sizes j
  have z : L c l ≤ w+60000000*j.s.high+3000*j.s.high := tsub_le_iff_right.mp w2
  rify at gap v1 z near o1 half big
  linarith only [gap,v1,z,near,o1,half,big]

/-- The line between two neighbours. -/
theorem gap_split (j : Stage (Assembly.receiver.design g) g.val) (side : Ten.nearSide j.s.next.B x k o)
    (home : members j.r j.h x t) (there : members j.r j.h o t) :
    ∃ c gap : ℕ, c < j.s.Q ∧ gap < j.s.B ∧ x = landAt j.s (!k) o c gap ∧ decide (c = 0 ∧ gap = 0) = decide (o = Ten.shift x k j.s.next.B) := by
  have w : j.s.next.B = j.s.B*j.s.Q := (limits j.s).1.trans (Nat.mul_comm _ _)
  have B0 : 0 < j.s.B := (limits j.s).2.1
  have off : (j.s.next.B:ℤ) ≤ if k then o-x else x-o := by
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢
    · have z : o+(j.s.next.B:ℤ) ≤ x := separate_members j.r j.h j.ground.regular there.cohort home.cohort side.2
      linarith only [z]
    have z : x+(j.s.next.B:ℤ) ≤ o := separate_members j.r j.h j.ground.regular home.cohort there.cohort side.1
    linarith only [z]
  obtain ⟨D,hD⟩ : ∃ D : ℕ, (D:ℤ) = (if k then o-x else x-o)-j.s.next.B := by
    refine ⟨((if k then o-x else x-o)-j.s.next.B).toNat,Int.toNat_of_nonneg ?_⟩
    cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega
  have dm := Nat.div_add_mod D j.s.B
  have small : D < j.s.B*j.s.Q := by
    rw [w] at hD side
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side hD <;> omega
  have eq : ((j.s.B:ℤ))*((D/j.s.B : ℕ):ℤ)+((D%j.s.B : ℕ):ℤ) = D := by exact_mod_cast dm
  have w' : (j.s.next.B:ℤ) = j.s.B*j.s.Q := by exact_mod_cast w
  refine ⟨D/j.s.B,D%j.s.B,(Nat.div_lt_iff_lt_mul B0).mpr (by rwa [Nat.mul_comm] at small),Nat.mod_lt _ B0,?_,?_⟩
  · unfold landAt
    have h : ((j.s.Q:ℤ)+((D/j.s.B : ℕ):ℤ))*(j.s.B:ℤ)+((D%j.s.B : ℕ):ℤ) = j.s.next.B+D := by rw [w',← eq]; ring
    rw [h]
    cases k <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at hD ⊢ <;> omega
  refine decide_eq_decide.mpr ?_
  have zero : (D/j.s.B = 0 ∧ D%j.s.B = 0) ↔ D = 0 := by
    constructor
    · rintro ⟨h1,h2⟩; rw [h1,h2] at dm; omega
    · rintro rfl; simp
  rw [zero]
  unfold Ten.shift
  cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hD ⊢ <;> omega

/-- The line stays around the task. -/
theorem line_around {gap : ℕ} (side : Ten.nearSide j.s.next.B e.x k o) (at' : e.x = landAt j.s (!k) o c gap) (on : i < 2*j.s.Q+c) :
    around e (lineAt j.s (!k) mine o c gap i) := by
  have w' : (j.s.next.B:ℤ) = j.s.Q*j.s.B := by exact_mod_cast (limits j.s).1
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have up : ((i:ℤ)+1)*j.s.B ≤ (2*(j.s.Q:ℤ)+c)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have z0 : (0:ℤ) ≤ (i:ℤ)*j.s.B := by positivity
  have c0 : (0:ℤ) ≤ (c:ℤ)*j.s.B := by positivity
  have r0 : (0:ℤ) ≤ if i < (if mine then j.s.Q else j.s.Q+c) then 0 else (gap:ℤ) := by split <;> omega
  have r1 : (if i < (if mine then j.s.Q else j.s.Q+c) then 0 else (gap:ℤ)) ≤ gap := by split <;> omega
  unfold landAt at at'
  unfold lineAt
  generalize (if i < (if mine then j.s.Q else j.s.Q+c) then 0 else (gap:ℤ)) = r at r0 r1 ⊢
  have e1 : ((j.s.Q:ℤ)+c)*(j.s.B:ℤ) = j.s.next.B+(c:ℤ)*j.s.B := by rw [w']; ring
  have e2 : (2*(j.s.Q:ℤ)+c)*(j.s.B:ℤ) = 2*j.s.next.B+(c:ℤ)*j.s.B := by rw [w']; ring
  have e3 : ((j.s.Q:ℤ)-1)*(j.s.B:ℤ) = j.s.next.B-j.s.B := by rw [w']; ring
  have e4 : ((i:ℤ)+1)*(j.s.B:ℤ) = (i:ℤ)*j.s.B+j.s.B := by ring
  rw [e1] at at'
  rw [e2,e4] at up
  rw [e3]
  generalize (i:ℤ)*(j.s.B:ℤ) = I at *
  generalize (c:ℤ)*(j.s.B:ℤ) = C at *
  refine around_of ?_ ?_ <;> cases k <;>
    simp only [Ten.nearSide,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at side at' ⊢ <;> omega

/-- **The mail delivers.** -/
theorem mail_of_single (R : Rule j) (S : Single j) (F : Filled g j) : Mail g j := by
  intro e init wide near hit P T L H p
  obtain ⟨lost,few,fill⟩ := F e init wide near hit P T L H p
  let q := itinerary e GTargets.relight_bound init
  let W : Finset (ℕ × ℕ) := (Finset.range 32 ×ˢ Finset.range 16).filter fun w =>
    risk (completed e).window (L w.1 w.2-3000*j.s.high) (H w.1 w.2)
  have one : W.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    rintro ⟨b,m⟩ ⟨c,l⟩ h1 h2
    obtain ⟨a1,r1⟩ := Finset.mem_filter.mp h1
    obtain ⟨a2,r2⟩ := Finset.mem_filter.mp h2
    simp only [Finset.mem_product,Finset.mem_range] at a1 a2
    rcases lt_trichotomy (16*b+m) (16*c+l) with lt|eq|lt
    · exact (p.one_strike a1.1 a1.2 a2.1 a2.2 lt r1 r2).elim
    · exact Prod.ext (by change b = c; omega) (by change m = l; omega)
    exact (p.one_strike a2.1 a2.2 a1.1 a1.2 lt r2 r1).elim
  have away {b m : ℕ} (hb : b < 32) (hm : m < 16) (free : (b,m) ∉ lost ∪ W) :
      (b,m) ∉ lost ∧ ¬risk (completed e).window (L b m-3000*j.s.high) (H b m) :=
    ⟨fun bad => free (Finset.mem_union_left _ bad),fun bad => free (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb,Finset.mem_range.mpr hm⟩,bad⟩))⟩
  obtain ⟨sp,Q,bl,co,_,uu⟩ := slot_sizes j
  have pr : j.s.compute ≤ j.s.process := by have := (stages j.s).2.2; omega
  have hslot {b m : ℕ} (hb : b < 32) (hm : m < 16) : ∃ q, 0 < q ∧ q ≤ 512 ∧ slotAge j.s b m = q*FiveEcho.spacing j.s :=
    ⟨16*b+m+1,by omega,by omega,rfl⟩
  refine ⟨lost ∪ W,(Finset.card_union_le _ _).trans (by omega),?_,?_⟩
  · intro b hb m hm free still i on _ op k o side ready
    obtain ⟨fr,dry⟩ := away hb hm free
    have f : Fair e q (slotAge j.s b m) (L b m) (H b m) := p.fair hb hm dry
    have cell := f.cell R (hslot hb hm) on op
    have bot₀ : L b m ∈ Set.Icc (L b m) (H b m) := ⟨le_rfl,f.order.le⟩
    obtain ⟨c,gap,cQ,small,at',tag⟩ := gap_split j side (f.row bot₀) (ready _ bot₀).1
    obtain ⟨mine,arm⟩ : ∃ mine, OneArm j (!k) mine o c gap (L b m) (H b m) := by
      rcases Nat.eq_zero_or_pos c with rfl|c0
      · exact ⟨true,by constructor <;> (intro i x y; omega)⟩
      exact fill b hb m hm fr still dry k o side ready c gap c0 cQ small at'
    have sz := f.size
    have bot : L b m ∈ Set.Icc (L b m) (H b m) := ⟨le_rfl,f.order.le⟩
    have top : H b m ∈ Set.Icc (L b m) (H b m) := ⟨f.order.le,le_rfl⟩
    have aL : heightAt j e.x q.pivot (L b m) = _ := f.lo.age
    have aH : heightAt j e.x q.pivot (H b m) = _ := f.hi.age
    obtain ⟨l,gl⟩ := q.above.age (n:=slotAge j.s b m+2*j.s.Q) (by omega) (by omega)
    have al : heightAt j e.x q.pivot l = _ := gl.age
    have dl : l ∈ Set.Icc (L b m) (H b m) := ⟨(f.lo.ordered gl (by omega)).le,(gl.ordered f.hi (by omega)).le⟩
    have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    have own (t) (ht : t ∈ Set.Icc (L b m) (H b m)) : rowHue j e.x t = rowHue j e.x e.u :=
      Deposit.own_hue q init (f.row ht) ⟨(le_self_add.trans f.warm).trans ht.1,ht.2.trans f.hi.hi.le⟩
    have w := S.word at' arm small cQ ready (fun t ht => f.row ht)
      (fun i hi t ht => still _ (line_around side at' hi) t ht)
      (fun i hi t ht => by
        have x := (f.even ht hi).1
        have y := (f.strand (Nat.lt_of_succ_lt q.above.core.inner.2)).mono t ht _ top ht.2
        omega) on cell dl (by have := (f.even dl on).2; omega)
      (by
        refine le_trans (add_le_add_right ?_ _) (f.pace bot dl dl.1 (r:=6*j.s.Q) (by omega) (by omega))
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact_mod_cast (by omega : 3*j.s.Q*2 ≤ 80*(6*j.s.Q)))
      (fun t ht up => by
        have x := (f.even ht on).1
        have lt := f.mono dl ht (by omega)
        refine le_trans (add_le_add_right ?_ _) (f.pace dl ht lt (r:=4000*j.s.Q) (by omega) (by omega))
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact_mod_cast (by omega : 200*j.s.Q ≤ 80*(4000*j.s.Q)))
      (b := decide ((c = 0 ∧ gap = 0) ∧ rowHue j o (L b m) = rowHue j e.x (L b m))) (fun t ht => by
        rw [own t ht,own _ bot,Deposit.hue_steady (fun t ht => (ready t ht).1)
          (still _ (Deposit.side_around side (ink_on (Ribbon.receiver305 g) j))) ht])
    rw [Bool.not_not] at w
    refine ⟨fun lane => by obtain ⟨s,ds,eq⟩ := w.2; exact ⟨s,ds,eq lane⟩,w.1.trans (decide_eq_decide.mpr ?_)⟩
    rw [own _ bot]
    exact and_congr (decide_eq_decide.mp tag) eq_comm
  intro b hb m hm free still i on _ op k none
  obtain ⟨_,dry⟩ := away hb hm free
  have f : Fair e q (slotAge j.s b m) (L b m) (H b m) := p.fair hb hm dry
  have sz := f.size
  have bot : L b m ∈ Set.Icc (L b m) (H b m) := ⟨le_rfl,f.order.le⟩
  have aL : heightAt j e.x q.pivot (L b m) = _ := f.lo.age
  refine S.silent (f.cell R (hslot hb hm) on op) on k (fun t ht => f.row ht) (fun x l u t ht => still x (around_of l u.le) t ht)
    (fun u hu up => ?_) none
  have x := (f.even hu on).1
  refine lt_of_lt_of_le (add_lt_add_right ?_ _) (f.pace bot hu hu.1 (r:=4000*j.s.Q) (by omega) (by omega))
  refine mul_lt_mul_of_pos_right ?_ ((limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1)
  exact_mod_cast (by omega : 7*j.s.Q < 80*(4000*j.s.Q))

/-- **The field from the receiver's rule, the mail for one sample at one cell, and the filling of the gaps.** -/
theorem ports_filled (R : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Rule j)
    (S : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Single j)
    (F : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Filled g j) :
    ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (_wet : e.Struck) (init : j.startBirth),
      MailTime.seen g j →
      let w := WorkBand.Cycle.Shelter.select e GTargets.relight_bound init
        (WorkBand.Cycle.Shelter.canonical e GTargets.relight_bound init)
      Twenty.guarded j.r j.h e.x e.a true → Gated.Near e → WorkBand.Cycle.Shelter.door g e w :=
  ports_mailed R fun g j init => mail_of_single (R g j init) (S g j init) (F g j init)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.ports_filled
