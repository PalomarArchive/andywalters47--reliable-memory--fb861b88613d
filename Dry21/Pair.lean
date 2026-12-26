module

public import Dry21.Capture
public import Gacs.Paper.S19.Continuity

/-! §19.5. On a two-period dry interval take the last two strict captures.
The real one-dwell renewal proof covers straddled rows as well. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15

theorem latest_before (stamp : captures j.r j.h o u) (uv : u < v) :
    ∃ w, u ≤ w ∧ w < v ∧ captures j.r j.h o w ∧
      ∀ t, w < t → t < v → ¬captures j.r j.h o t := by
  let dates := (Finset.range (⌊v⌋₊+1)).filter fun n : ℕ =>
    (n:Time) < v ∧ captures j.r j.h o n
  have includeDate {t : Time} (lt : t < v) (h : captures j.r j.h o t) :
      ∃ i ∈ dates, t = (i:Time) := by
    obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline h.1
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_floor_iff zero_le).mpr lt.le)),lt,h⟩,rfl⟩
  obtain ⟨i,hi,ui⟩ := includeDate uv stamp
  have ne : dates.Nonempty := ⟨i,hi⟩
  have h : ((dates.max' ne):Time) < v ∧ captures j.r j.h o (dates.max' ne) :=
    (Finset.mem_filter.mp (Finset.max'_mem dates ne)).2
  refine ⟨_,ui.le.trans (Nat.cast_le.mpr (Finset.le_max' _ _ hi)),h.1,h.2,?_⟩
  intro t l r c
  obtain ⟨q,hq,rfl⟩ := includeDate r c
  exact l.not_ge (Nat.cast_le.mpr (Finset.le_max' _ _ hq))

theorem dry_links (dry : j.clearBand o a v)
    (held : ∀ t ∈ Set.Icc a v, Nineteen.cohort j.r j.h o t)
    (early : clockDate j.s a 56000010 ≤ u) (stamp : candidate j.r j.h o u) :
    linkedDates j.r j.h o u v := by
  have date : a+56000001*j.s.high ≤ u := by
    simpa only [clockDate,Nat.cast_ofNat] using
      (clockDate_mono j.s a (by decide : 56000001 ≤ 56000010)).trans early
  apply Nineteen.cohort.link (M:=j.M) stamp j.ground.regular rfl rfl rfl j.ground.tests
    (fun t h => held t ⟨(le_self_add.trans date).trans h.1,h.2⟩)
  rintro t ht z l r ⟨y,i,h⟩
  have bound := lt_of_add_lt_add_right ((date.trans ht.1).trans_lt l)
  refine dry y ?_ z (bound.trans_le le_self_add) (r.trans (add_le_add_left ht.2 _)) h
  rw [Ten.in_I] at i
  simp only [Bool.false_eq_true,ite_false] at i
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at i
  unfold reach
  omega

structure DryPair (o : ℤ) (a v u w : Time) : Prop where
  dry : j.clearBand o a v
  early : clockDate j.s a 56000010 ≤ u
  first : captures j.r j.h o u
  second : captures j.r j.h o w
  order : u < w
  strict : w < v
  between : ∀ t, u < t → t < w → ¬captures j.r j.h o t
  final : ∀ t, w < t → t < v → ¬captures j.r j.h o t
  link : linkedDates j.r j.h o u v

theorem dry_pair (room : Lift21.wideEnough ≤ j.s.plan.R)
    (f : funded j.s) (dry : j.clearBand o a v)
    (span : a+2*j.s.next.high = v)
    (held : ∀ t ∈ Set.Icc a v, Nineteen.cohort j.r j.h o t) :
    ∃ u w, j.DryPair o a v u w := by
  rw [two_mul,← add_assoc] at span
  have mid : a+j.s.next.high ≤ v := le_self_add.trans span.le
  obtain ⟨p,early,pm,pc⟩ := j.dry_capture room f (o:=o) (a:=a)
    (fun y h t l r => dry y h t l (r.trans (add_le_add_left mid _)))
    rfl (fun t d => held t ⟨d.1,d.2.trans mid⟩)
  obtain ⟨q,mq,qv,qc⟩ := j.dry_capture room f (o:=o)
    (fun y h t l r => dry y h t (le_self_add.trans_lt l) r)
    span.symm (fun t d => held t ⟨le_self_add.trans d.1,d.2⟩)
  obtain ⟨w,qw,wv,wc,final⟩ := j.latest_before qc qv
  have pw := pm.trans_le ((le_self_add.trans mq.le).trans qw)
  obtain ⟨u,pu,uw,uc,between⟩ := j.latest_before pc pw
  have lead := early.le.trans pu
  exact ⟨u,w,dry,lead,uc,wc,uw,wv,between,final,j.dry_links dry held lead uc.1⟩

end Stage
end
end Gacs.Paper.Frontier

