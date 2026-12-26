module

public import Ports.Filled
public import Calm24
public import Told24
public import Steady24
public import Voice24
public import Sided24
public import Apart24
public import Unsound24
public import Groups24

/-! commonLatch on the joint tree, 24 Dec. **One sound sample of the kept group, for a clear task.**
Clear twin of `Ports.Voice.one_sound`: among sixteen samples, five lost, one met by each side date's window,
two unsound per side before and after that side's date: 5+2+8 = 15 < 16. -/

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

variable {v : Bool → Time}

theorem pick_free16 {A B C : Finset ℕ} (a : A.card ≤ 5) (b : B.card ≤ 2) (c : C.card ≤ 8) :
    ∃ m < 16, m ∉ A ∧ m ∉ B ∧ m ∉ C := by
  by_contra! all
  have sub : Finset.range 16 ⊆ (A ∪ B) ∪ C := by
    intro m hm
    have hm := Finset.mem_range.mp hm
    by_contra no
    simp only [Finset.mem_union,not_or] at no
    exact no.2 (all m hm no.1.1 no.1.2)
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  omega

theorem one_sound_clear (lost : Finset ℕ) (five : lost.card ≤ 5) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cold : e.clearWork)
    (sc : ∀ k, Clear24.SideClean e k (v k)) (cap : captures j.r j.h e.x e.u)
    (cal : Calendar e lo hi) (first : e.u+1002*arc j.s ≤ lo 0)
    (apart : ∀ r, r+1 < 16 → hi r+(1002*arc j.s+40*j.s.high) < lo (r+1)) :
    ∃ m < 16, m ∉ lost ∧ (∀ k, Sound e k lo hi m) ∧ (∀ k, OffDate j lo hi (v k) m) ∧
      ∀ x, around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true := by
  obtain ⟨one,_,_,_⟩ := arc_sizes j
  have clean := clean_sides (sc false) (sc true)
  have late := capture_late cap
  change 100000000000*j.s.high ≤ e.u at late
  have start (k : Bool) : v k-20*j.s.high+20*j.s.high ≤ v k ∨ v k+20*j.s.high ≤ e.u := by
    rcases le_total (20*j.s.high) (v k) with h|h
    · exact .inl (tsub_add_cancel_of_le h).le
    right
    rify at h late one ⊢; linarith only [h,late,one]
  have life (r) (on : r < 16) : e.u ≤ lo r ∧ hi r ≤ e.v := by
    have len := cal.span r on
    exact ⟨(cal.soon r on _ ⟨le_rfl,len⟩).1.le,(soon_open init (cal.soon r on _ ⟨len,le_rfl⟩)).2.le⟩
  have zero (r) (on : r < 16) : lo 0 ≤ lo r := by
    rcases Nat.eq_zero_or_pos r with h|h
    · rw [h]
    exact (cal.span 0 (by omega)).trans (le_self_add.trans (cal.apart 0 r h on))
  let U (w : Bool × Bool) : Finset ℕ := (Finset.range 16).filter fun r =>
    (∀ k, OffDate j lo hi (v k) r) ∧
    (if w.2 then hi r+20*j.s.high < v w.1 else v w.1+20*j.s.high+1002*arc j.s < lo r) ∧
      ¬Sound e w.1 lo hi r
  have few2 (w : Bool × Bool) : (U w).card ≤ 2 := by
    by_cases side : w.2 = true
    · refine two_unsound_side (k:=w.1) (d:=e.u) (T:=min (v w.1-20*j.s.high) e.v) init wide clean
        (sc w.1) cold cal le_rfl (min_le_right _ _)
        ((start w.1).imp_left ((add_le_add_left (min_le_left _ _) _).trans)) ?_ ?_ ?_
      · intro r on
        obtain ⟨r16,_,st,_⟩ := Finset.mem_filter.mp on
        have r16 := Finset.mem_range.mp r16
        rw [ite_eq_left side] at st
        exact ⟨r16,first.trans (zero r r16),le_min (lt_tsub_iff_right.mpr st).le (life r r16).2⟩
      · intro r on t ht
        obtain ⟨_,off,_,_⟩ := Finset.mem_filter.mp on
        exact ⟨(off false).out ht,(off true).out ht⟩
      exact fun r on => (Finset.mem_filter.mp on).2.2.2
    refine two_unsound_side (k:=w.1) (d:=max e.u (v w.1+20*j.s.high)) (T:=e.v) init wide clean
      (sc w.1) cold cal (le_max_left _ _) le_rfl (.inr (le_max_right _ _)) ?_ ?_ ?_
    · intro r on
      obtain ⟨r16,_,st,_⟩ := Finset.mem_filter.mp on
      have r16 := Finset.mem_range.mp r16
      rw [ite_eq_right side] at st
      refine ⟨r16,?_,(life r r16).2⟩
      rcases le_total e.u (v w.1+20*j.s.high) with h|h
      · rw [max_eq_right h]; exact st.le
      rw [max_eq_left h]; exact first.trans (zero r r16)
    · intro r on t ht
      obtain ⟨_,off,_,_⟩ := Finset.mem_filter.mp on
      exact ⟨(off false).out ht,(off true).out ht⟩
    exact fun r on => (Finset.mem_filter.mp on).2.2.2
  have h8 : (Finset.univ.biUnion U).card ≤ 8 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun w _ => few2 w).trans ?_)
    simp
  obtain ⟨z,hz⟩ : ∃ z : Bool → ℕ, ∀ k, ∀ r < 16, r ≠ z k → OffDate j lo hi (v k) r := by
    have h (k : Bool) := one_lost (n:=16) (lo:=lo) (hi:=hi) (s:=v k-20*j.s.high)
      (c:=1002*arc j.s+40*j.s.high) cal.span apart
    exact ⟨fun k => (h k).choose,fun k => (h k).choose_spec⟩
  obtain ⟨m,on,kept,nz,nU⟩ := pick_free16 five (Finset.card_le_two (a:=z false) (b:=z true)) h8
  have off (k : Bool) : OffDate j lo hi (v k) m := by
    refine hz k m on fun eq => nz ?_
    cases k <;> simp [eq]
  refine ⟨m,on,kept,fun k => ?_,off,fun x hx t ht => ?_⟩
  · by_contra bad
    rcases (off k).split with a|a
    · exact nU (Finset.mem_biUnion.mpr ⟨(k,true),Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,off,a,bad⟩⟩)
    exact nU (Finset.mem_biUnion.mpr ⟨(k,false),Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,off,a,bad⟩⟩)
  have date : t ∈ Set.Icc e.u e.v := ⟨(life m on).1.trans ht.1,ht.2.trans (life m on).2⟩
  exact clean.tested hx date ⟨((off false).out ht).imp_right fun h => le_self_add.trans h,
    ((off true).out ht).imp_right fun h => le_self_add.trans h⟩

#print axioms one_sound_clear
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
