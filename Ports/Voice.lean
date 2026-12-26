module

public import Ports.Steady
public import Ports.Four

/-! CLAUDE_1, 24 December 2026. §§10.4, 18, 19.5, 20.2. **Samples counted by who sends.** A sample is sound for a side if one
colony there lets all its cells send throughout, or if nobody there sends or is shown. The letter of a sending colony does
not matter. On a stretch without strikes a side then fails at most two samples: of any three, a word in the middle
one makes the first or the last of them ready. -/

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
open WorkBand.Cycle.Deposit (Airing)
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o y : ℤ} {c d s t T v₀ : Time} {lo hi : ℕ → Time}

/-- Some cell of the colony at `o` passes the age gate. -/
def Speaks (j : MachineStage g) (o : ℤ) (t : Time) : Prop :=
  ∃ x, belonging j.A o x t ∧ Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true

/-- A sample which one colony on side `k` can fill, or which nobody disturbs. -/
def Sound (e : j.Task) (k : Bool) (lo hi : ℕ → Time) (r : ℕ) : Prop :=
  (∃ o, Ten.nearSide j.s.next.B e.x k o ∧ ∀ t ∈ Set.Icc (lo r) (hi r), Ready j o t) ∨
    ∀ t ∈ Set.Icc (lo r) (hi r), ∀ o, Ten.nearSide j.s.next.B e.x k o → ¬Speaks j o t ∧ ¬Shown e k o t

/-- A colony which speaks has a current word. -/
theorem Airing.word (A : Airing e o v₀ d t) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (side : Ten.nearSide j.s.next.B e.x k o) :
    members j.r j.h o t ∧ ∃ f, currentWord j.r j.h o f t ∧ j.paints (decoded j.r j.h o t) (wordOf j o f) := by
  obtain ⟨x,here,gate⟩ := A.cell
  exact told init wide near hit side A.soon A.start A.off A.early A.room here gate

/-- **At most two unsound samples** for a side on one stretch without strikes. -/
theorem two_unsound {P : Finset ℕ} (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (calm : Calm e v₀) (cal : Calendar e lo hi)
    (start : e.u ≤ d) (stop : T ≤ e.v) (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)
    (on : ∀ r ∈ P, r < 16 ∧ d+1002*arc j.s ≤ lo r ∧ hi r ≤ T) (bad : ∀ r ∈ P, ¬Sound e k lo hi r) : P.card ≤ 2 := by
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
  obtain ⟨f,x,xw,wx,cur⟩ : ∃ f x, x ≤ w ∧ w < x+2*halfRead j.s ∧ Nineteen.supported j.r j.h o f x := by
    by_cases cell' : Speaks j o w
    swap
    · exact (cell cell').support
    have A : Airing e o v₀ d w := by
      refine ⟨cal.soon _ on1.1 w hw,start,off.imp_left (le_trans (add_le_add_left (hw.2.trans on1.2.2) _)),?_,?_,cell'⟩
      · rify at start low big half o1 ⊢; linarith only [start,low,big,half,o1]
      rify at low big half o1 ⊢; linarith only [low,big,half,o1]
    obtain ⟨_,f,cur,_⟩ := Airing.word A init wide near hit side
    refine ⟨f,w,le_rfl,lt_add_of_pos_right _ ?_,cur.1⟩
    rify at half o1 ⊢; linarith only [half,o1]
  have clear := calm k o d T side start stop off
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

/-- **A sample which is sound for both sides.** Of sixteen samples the strike spoils one and each side at most four, so even
if six more are given up, one is left. -/
theorem one_sound (lost : Finset ℕ) (six : lost.card ≤ 6) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (cal : Calendar e lo hi) (first : e.u+1002*arc j.s ≤ lo 0)
    (start : s+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ e.u) (stop : v₀+20*j.s.high+1002*arc j.s ≤ s+c)
    (apart : ∀ r, r+1 < 16 → hi r+c < lo (r+1)) :
    ∃ m < 16, m ∉ lost ∧ (∀ k, Sound e k lo hi m) ∧ (hi m < s ∨ s+c < lo m) ∧
      ∀ x, around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true := by
  have calm := calm_of near hit
  have life (r) (on : r < 16) : e.u ≤ lo r ∧ hi r ≤ e.v := by
    have len := cal.span r on
    exact ⟨(cal.soon r on _ ⟨le_rfl,len⟩).1.le,(soon_open init (cal.soon r on _ ⟨len,le_rfl⟩)).2.le⟩
  have zero (r) (on : r < 16) : lo 0 ≤ lo r := by
    rcases Nat.eq_zero_or_pos r with h|h
    · rw [h]
    exact (cal.span 0 (by omega)).trans (le_self_add.trans (cal.apart 0 r h on))
  let P (k : Bool) := (Finset.range 16).filter fun r => hi r < s ∧ ¬Sound e k lo hi r
  let Q (k : Bool) := (Finset.range 16).filter fun r => s+c < lo r ∧ ¬Sound e k lo hi r
  have before (k : Bool) : (P k).card ≤ 2 := by
    refine two_unsound (k:=k) (d:=e.u) (T:=min s e.v) init wide near hit calm cal le_rfl (min_le_right _ _)
      (start.imp_left ((add_le_add_left (min_le_left _ _) _).trans)) ?_ fun r on => (Finset.mem_filter.mp on).2.2
    intro r on
    obtain ⟨on,early,_⟩ := Finset.mem_filter.mp on
    have on := Finset.mem_range.mp on
    exact ⟨on,first.trans (zero r on),le_min early.le (life r on).2⟩
  have after (k : Bool) : (Q k).card ≤ 2 := by
    refine two_unsound (k:=k) (d:=max e.u (v₀+20*j.s.high)) (T:=e.v) init wide near hit calm cal (le_max_left _ _) le_rfl
      (.inr (le_max_right _ _)) ?_ fun r on => (Finset.mem_filter.mp on).2.2
    intro r on
    obtain ⟨on,later,_⟩ := Finset.mem_filter.mp on
    have on := Finset.mem_range.mp on
    refine ⟨on,?_,(life r on).2⟩
    rcases le_total e.u (v₀+20*j.s.high) with h|h
    · rw [max_eq_right h]; exact stop.trans later.le
    rw [max_eq_left h]; exact first.trans (zero r on)
  let other := (P false ∪ Q false) ∪ (P true ∪ Q true)
  have few : other.card ≤ 8 := by
    have h1 := Finset.card_union_le (P false ∪ Q false) (P true ∪ Q true)
    have h2 := Finset.card_union_le (P false) (Q false)
    have h3 := Finset.card_union_le (P true) (Q true)
    have h4 := before false
    have h5 := before true
    have h6 := after false
    have h7 := after true
    change ((P false ∪ Q false) ∪ (P true ∪ Q true)).card ≤ 8
    omega
  obtain ⟨z,hz⟩ := one_lost (s:=s) cal.span apart
  obtain ⟨m,mem,free⟩ : ∃ m ∈ Finset.range 16, m ∉ insert z (other ∪ lost) := by
    by_contra! all
    have h := Finset.card_le_card (show Finset.range 16 ⊆ insert z (other ∪ lost) from all)
    rw [Finset.card_range] at h
    have h1 := Finset.card_insert_le z (other ∪ lost)
    have h2 := Finset.card_union_le other lost
    omega
  have small := Finset.mem_range.mp mem
  rw [Finset.mem_insert,Finset.mem_union] at free
  push Not at free
  obtain ⟨ne,good,kept⟩ := free
  have away := hz m small ne
  refine ⟨m,small,kept,fun k => ?_,away,fun x hx t ht => ?_⟩
  · by_contra bad
    apply good
    have mem : m ∈ P k ∪ Q k := by
      rcases away with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,h,bad⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,h,bad⟩)
    cases k
    · exact Finset.mem_union_left _ mem
    exact Finset.mem_union_right _ mem
  refine tested near hit hx ⟨(life m small).1.trans ht.1,ht.2.trans (life m small).2⟩ ?_
  rcases away with q|q
  · exact start.imp (fun h => (add_le_add_left (ht.2.trans q.le) _).trans h) fun h => h.trans ((life m small).1.trans ht.1)
  exact .inr (((le_self_add).trans stop).trans (q.le.trans ht.1))

/-- **No shown colony overlaps one which speaks.** -/
theorem speaker_apart (A : Airing e o v₀ d t) (init : j.startBirth) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (side : Ten.nearSide j.s.next.B e.x k o)
    (shown : j.U.L.present (decoded j.r j.h y t)) : y = o ∨ (j.s.next.B:ℤ) ≤ |y-o| := by
  obtain ⟨x,here,gate⟩ := A.cell
  have open' := soon_open init A.soon
  have calm := calm_of near hit k o d t side A.start open'.2.le A.off
  obtain ⟨one,half,_⟩ := sizes j
  have early := A.early
  have room := A.room
  have lagged : 11000000000*halfRead j.s ≤ t := le_trans
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) early
  let b := t-11000000000*halfRead j.s
  have lag : b+11000000000*halfRead j.s = t := tsub_add_cancel_of_le lagged
  have ts : MailTime.soon g j e b := by
    refine ⟨?_,(le_self_add.trans lag.le).trans A.soon.2⟩
    rify at early lag one half ⊢; linarith only [early,lag,one,half]
  have room' : d+10*j.s.high+12000000000*halfRead j.s ≤ t := by
    rify at room one ⊢; linarith only [room,one]
  obtain ⟨a,_,at',strip⟩ := Sender.senderStrip init ts calm here gate room' lag
  obtain ⟨v,l,_⟩ := Nineteen.actual j.r j.h j.gridline shown
  have vt := l.1
  have near' := l.2.1
  rw [two_halves,←two_mul] at near'
  have row := (strip.rows v ⟨by
    have := le_self_add.trans at'
    rify at this lag near' ⊢; linarith only [this,lag,near',NNReal.coe_nonneg (halfRead j.s)],vt⟩).cohort
  have other : cohort j.r j.h y v := l.2.2.1.2.2
  rcases lt_trichotomy y o with h|h|h
  · have : y+(j.s.next.B:ℤ) ≤ o := separate_members j.r j.h j.ground.regular other row h
    right; rw [le_abs]; right; omega
  · exact .inl h
  have : o+(j.s.next.B:ℤ) ≤ y := separate_members j.r j.h j.ground.regular row other h
  right; rw [le_abs]; left; omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.one_sound
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.speaker_apart
