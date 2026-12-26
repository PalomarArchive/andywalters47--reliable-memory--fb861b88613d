module

public import Ports.Filled
public import Mail24

/-! commonLatch on the joint tree, 24 Dec. **Single samples for a clear task, from the arm.**
`FilledC` is `Span.Filled` with `e.clearWork` in place of the strike (the body is word for word the same);
`mail_clear` is CLAUDE_1's `mail_of_single`, unchanged: its proof never uses the strike.
`clear_relay`: rule + single cell + arm ⇒ a kept group of sixteen samples for every clear task. -/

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


/-- The arm stands, for a clear task. Same statement as `Filled`, for tasks whose home body is not hit. -/
def FilledC (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : Prop :=
  ∀ (e : j.Task) (init : j.startBirth), Twenty.guarded j.r j.h e.x e.a true → e.clearWork →
    ∀ P T L H, Plan e (itinerary e GTargets.relight_bound init) P T L H →
      ∃ lost : Finset (ℕ × ℕ), lost.card ≤ 4 ∧ ∀ b < 32, ∀ m < 16, (b,m) ∉ lost → Deposit.Quiet e (L b) (H b) m →
        ¬risk (completed e).window (L b m-3000*j.s.high) (H b m) → ∀ k o, Ten.nearSide j.s.next.B e.x k o →
        (∀ t ∈ Set.Icc (L b m) (H b m), Thrust.Ready j o t) → ∀ c gap, 0 < c → c < j.s.Q → gap < j.s.B →
          e.x = landAt j.s (!k) o c gap → ∃ mine, OneArm j (!k) mine o c gap (L b m) (H b m)

/-- **The mail delivers, for a clear task.** -/
theorem mail_clear (R : Rule j) (S : Single j) (F : FilledC g j) : MailC g j := by
  intro e init wide cold P T L H p
  obtain ⟨lost,few,fill⟩ := F e init wide cold P T L H p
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

/-- **A kept group of sixteen samples for every clear task**, from the receiver's rule, the mail for one
sample at one cell, and the arm. At most five of the sixteen are lost. -/
theorem clear_relay (R : Rule j) (S : Single j) (F : FilledC g j) (e : j.Task) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cold : e.clearWork) :
    ∃ z lo hi lost, Deposit.Relayed e (itinerary e GTargets.relight_bound init) z lo hi lost ∧ lost.card ≤ 5 :=
  relay_clear R (mail_clear R S F) e init wide cold

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.mail_clear
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.clear_relay
