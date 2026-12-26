module

public import Basin23.Result
public import Lantern23.Beacon

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

namespace HighSea
variable {p : Slot r init} {c h V : Time} {i : ℕ}

/-- Both launches end with a late active read or at their own first summit. -/
structure ReadEnd (p : Slot r init) (h V : Time) : Prop where
  lo : p.p.u ≤ h
  hit : r.z+400*halfRead j.s ≤ h
  length : h+12*halfRead j.s = V
  summit : V ≤ p.s.summit
  endAt : V ≤ r.T
  large : j.s.process+990000000000000*j.s.Q <
    (stateRow j.r j.h p.p.y V p.s.pivot).age.val

theorem readEnd (p : Slot r init)
    (after : r.z+2000*halfRead j.s ≤ p.s.summit)
    (hot : j.s.process+1000000000000000*j.s.Q < (j.data r.y r.T).core.val.age.val) :
    ∃ h, ReadEnd p h (min r.T p.s.summit) := by
  let v := min r.T p.s.summit
  have Q := stockWidth j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have date : r.z+500*halfRead j.s ≤ v := by
    apply le_min r.offset
    rify at after H hi ⊢;linarith only [after,H,hi]
  have fee : 12*halfRead j.s ≤ v :=
    (mul_le_mul_of_nonneg_right (by norm_num : (12:Time) ≤ 500) zero_le).trans (le_add_self.trans date)
  obtain ⟨w,eq⟩ := exists_add_of_le fee
  rw [add_comm] at eq
  have first := p.first
  have start : p.p.u ≤ w := by
    rify at date first H hi eq ⊢;linarith only [date,first,H,hi,eq]
  refine ⟨w,start,?_,eq.symm,min_le_right _ _,min_le_left _ _,?_⟩
  · rify at date H hi eq ⊢;linarith only [date,H,hi,eq]
  rcases le_total p.s.summit r.T with left|right
  · rw [min_eq_right left]
    have top := p.s.above.summit
    unfold Stage.beforeEnd at top
    have room := wakeVast j.s (Assembly.receiver.room g)
    omega
  rw [min_eq_left right]
  have startT : p.p.u ≤ r.T := start.trans (le_self_add.trans (eq.ge.trans (min_le_left _ _)))
  have dry : j.clearBand p.p.y (r.z+18*j.s.high) r.T := by rw [p.home];exact r.dry
  have mm : members j.r j.h p.p.y r.T := by
    by_contra bad
    obtain ⟨q,⟨_,y,zone,_,hit⟩,rb,ur⟩ := (p.s.above.measured r.T ⟨startT,right⟩).2.2 bad
    have small : j.reach p.p.y y := by
      rw [Ten.in_I] at zone
      simp only [Bool.false_eq_true,ite_false] at zone
      unfold Stage.reach;omega
    apply dry y small q _ rb hit
    have more := r.offset
    rify at ur more H hi ⊢
    linarith only [ur,more,H,hi]
  have mem : belonging j.A p.p.y r.y r.T := by rw [p.home];exact r.mem
  suffices ∀ x, belonging j.A p.p.y x r.T →
      j.s.process+1000000000000000*j.s.Q < (j.data x r.T).core.val.age.val →
      j.s.process+990000000000000*j.s.Q < (stateRow j.r j.h p.p.y r.T p.s.pivot).age.val
    from this _ mem hot
  intro x here big
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) here
  change j.s.process+1000000000000000*j.s.Q < (stateRow j.r j.h p.p.y r.T i).age.val at big
  have common := Nat.lt_of_succ_lt p.s.above.core.inner.2
  have step := pitch_distance (n:=j.s.Q) mm.2.1 common _ on (by omega) (by omega)
  omega

#print axioms readEnd

namespace ReadEnd
variable (q : ReadEnd p h V)
include q
theorem full (t : Time) (h₀ : t ∈ Set.Icc h V) : members j.r j.h p.p.y t := by
  have dry : j.clearBand p.p.y (r.z+18*j.s.high) r.T := by rw [p.home];exact r.dry
  by_contra bad
  obtain ⟨u,⟨_,y,zone,_,hit⟩,rb,ur⟩ :=
    (p.s.above.measured t ⟨q.lo.trans h₀.1,h₀.2.trans q.summit⟩).2.2 bad
  have small : j.reach p.p.y y := by
    rw [Ten.in_I] at zone
    simp only [Bool.false_eq_true,ite_false] at zone
    unfold Stage.reach;omega
  apply dry y small u _ (rb.trans (add_le_add_left (h₀.2.trans q.endAt) _)) hit
  have more := q.hit.trans h₀.1
  have H := Span.wide j
  have hi := Damage.positive j.s
  rify at ur more H hi ⊢;linarith only [ur,more,H,hi]

theorem window (i : ℕ) (on : i < j.s.Q) :
    MemberRun j.A (Nineteen.place j.s p.p.y i) h V ∧
      ∀ t ∈ Set.Icc h V, Beacon.Contact j p.p.y t i ∧
        j.s.process+900000000000000*j.s.Q < (stateRow j.r j.h p.p.y t i).age.val ∧
        (t < V → (stateRow j.r j.h p.p.y t i).age.val < j.s.U-1) := by
  have dry : j.clearBand p.p.y (r.z+18*j.s.high) r.T := by rw [p.home];exact r.dry
  have span : h ≤ V := le_self_add.trans q.length.le
  have safe : j.pitchGuard p.p.y h V := by
    apply j.pitch_dry (u:=r.z+18*j.s.high)
      (fun z d v l w => dry z d v l (w.trans (add_le_add_left q.endAt _))) _ span (fun t ht _ => q.full t ht)
    have more := q.hit
    have H := Span.wide j
    have hi := Damage.positive j.s
    rify at more H hi ⊢;linarith only [more,H,hi]
  have run : MemberRun j.A (Nineteen.place j.s p.p.y i) h V :=
    ⟨j.ground,span,fun u hu => ((q.full u hu).2.2 i on).2,safe i on⟩
  refine ⟨run,?_⟩
  intro t ht
  have now := q.full t ht
  have hi := q.summit
  have start := q.lo.trans ht.1
  have Q := stockWidth j
  have common := Nat.lt_of_succ_lt p.s.above.core.inner.2
  have step := pitch_distance (n:=j.s.Q) now.2.1 common _ on (by omega) (by omega)
  have back := pitch_distance (n:=j.s.Q) now.2.1 on _ common (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · apply Beacon.linked run (q.full _ ⟨le_rfl,span⟩) on ht
    · exact fun k ok _ => (now.2.2 k ok).2
    intro k ok dir l
    cases dir
    · change k+1=i at l
      subst i
      exact Thirteen.swap _ _ _ (now.1.1.2 k on)
    change i+1=k at l
    subst k
    exact now.1.1.2 i ok
  · have late : V ≤ t+((12*j.s.Q:ℕ):Time)*j.s.high := by
      apply q.length.ge.trans
      unfold halfRead
      push_cast
      rw [mul_assoc]
      exact add_le_add_left ht.1 _
    have drift := j.body_drift (n:=12*j.s.Q) (p.s.above.life.during start ht.2 hi) late
      (fun u hu => (p.s.above.measured _ ⟨start.trans hu.1,hu.2.trans hi⟩).2.1)
    change (stateRow j.r j.h p.p.y V p.s.pivot).age.val ≤
      (stateRow j.r j.h p.p.y t p.s.pivot).age.val+2*(12*j.s.Q)+2 at drift
    have large := q.large
    omega
  · intro earlier
    have pre := p.s.above.young t ⟨start,earlier.trans_le hi⟩
    unfold Stage.beforeEnd at pre
    omega

#print axioms window
