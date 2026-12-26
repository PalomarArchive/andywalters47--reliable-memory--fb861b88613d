module

public import Ports.Filled
public import Calm24
public import Told24
public import Steady24
public import Voice24
public import Sided24
public import Apart24

/-! commonLatch on the joint tree, 24 Dec. **At most two unsound samples per side and stretch, for a clear task.**
Clear twin of `Ports.Voice.two_unsound` (CLAUDE_1's proof). The stretch is kept off the side's own
island date only; the samples are off both dates. The loud colony is a full body from the home
(`far_speaker`, `far_shown`), so its band is undamaged on the stretch (`SideClean.band`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit (Airing AiringC)
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o y : ℤ} {c d s t T v₀ v₁ : Time} {lo hi : ℕ → Time}

theorem two_unsound_side {P : Finset ℕ} {vk : Time} (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (clean : Clear24.Clean e v₀ v₁) (sc : Clear24.SideClean e k vk) (cold : e.clearWork) (cal : Calendar e lo hi)
    (start : e.u ≤ d) (stop : T ≤ e.v) (off : T+20*j.s.high ≤ vk ∨ vk+20*j.s.high ≤ d)
    (on : ∀ r ∈ P, r < 16 ∧ d+1002*arc j.s ≤ lo r ∧ hi r ≤ T)
    (out : ∀ r ∈ P, ∀ t ∈ Set.Icc (lo r) (hi r),
      (t+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high+1002*arc j.s ≤ t) ∧
      (t+20*j.s.high ≤ v₁ ∨ v₁+20*j.s.high+1002*arc j.s ≤ t)) (bad : ∀ r ∈ P, ¬Sound e k lo hi r) : P.card ≤ 2 := by
  by_contra! more
  obtain ⟨Q,sub,three⟩ := Finset.exists_subset_card_eq (show 3 ≤ P.card by omega)
  let q := Q.orderEmbOfFin three
  have at' (i) : q i ∈ P := sub (Q.orderEmbOfFin_mem three i)
  have one : q 0 < q 1 := q.strictMono (by decide)
  have two : q 1 < q 2 := q.strictMono (by decide)
  obtain ⟨o1,half,big,_⟩ := arc_sizes j
  have g1 := cal.apart _ _ one (on _ (at' 1)).1
  have g2 := cal.apart _ _ two (on _ (at' 2)).1
  have loud := bad _ (at' 1)
  unfold Sound at loud
  push Not at loud
  obtain ⟨w,hw,o,side,cell⟩ := loud.2
  have on1 := on _ (at' 1)
  have low := on1.2.1.trans hw.1
  have sw := cal.soon _ on1.1 w hw
  have far : (j.s.next.B:ℤ) ≤ |o-e.x| := by
    by_cases cell' : Speaks j o w
    · exact far_speaker clean init sw ((add_le_add_left start _).trans low) (out _ (at' 1) w hw).1
        (out _ (at' 1) w hw).2 side cell'
    exact far_shown init sw (cell cell')
  have clear := sc.band cold side far start stop off
  obtain ⟨f,x,xw,wx,cur⟩ : ∃ f x, x ≤ w ∧ w < x+2*halfRead j.s ∧ Nineteen.supported j.r j.h o f x := by
    by_cases cell' : Speaks j o w
    swap
    · exact (cell cell').support
    have A : AiringC e o d w := by
      refine ⟨sw,start,fun z reach u lo' hi' => clear z reach u lo' (hi'.trans (add_le_add_left (hw.2.trans on1.2.2) _)),?_,?_,cell'⟩
      · rify at start low big half o1 ⊢; linarith only [start,low,big,half,o1]
      rify at low big half o1 ⊢; linarith only [low,big,half,o1]
    obtain ⟨_,f,cur,_⟩ := AiringC.word_calm A init wide side
    refine ⟨f,w,le_rfl,lt_add_of_pos_right _ ?_,cur.1⟩
    rify at half o1 ⊢; linarith only [half,o1]
  have pair : ∀ t ∈ Set.Icc (lo (q 0)) (hi (q 0)), ∀ u ∈ Set.Icc (lo (q 2)) (hi (q 2)), Ready j o t ∨ Ready j o u := by
    intro t ht u hu
    have s1 := cal.soon _ (on _ (at' 0)).1 t ht
    have s2 := cal.soon _ (on _ (at' 2)).1 u hu
    have begin' := (on _ (at' 0)).2.1
    refine first_or_last init clear ?_ ?_ ?_ (hu.2.trans (on _ (at' 2)).2.2) ?_ cur
    · refine le_trans ?_ (begin'.trans ht.1)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    · have h := ht.2
      have l := hw.1
      rify at g1 h l wx big half o1 ⊢; linarith only [g1,h,l,wx,big,half,o1]
    · have h := hu.1
      have l := hw.2
      rify at g2 h l xw big half o1 ⊢; linarith only [g2,h,l,xw,big,half,o1]
    have h1 := s1.1
    have h2 := s2.2
    rify at h1 h2 ⊢; linarith only [h1,h2,NNReal.coe_nonneg j.s.next.low]
  by_cases h : ∀ t ∈ Set.Icc (lo (q 0)) (hi (q 0)), Ready j o t
  · exact bad _ (at' 0) (.inl ⟨o,side,h⟩)
  push Not at h
  obtain ⟨t,ht,no⟩ := h
  exact bad _ (at' 2) (.inl ⟨o,side,fun u hu => (pair t ht u hu).resolve_left no⟩)

#print axioms two_unsound_side
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
