module

public import Estuary23.Pin
public import Harbor23.Result
public import Gacs.Paper.Frontier.DuetAnchor
public import Survey23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 1350000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x : ℤ}
  {s t u v a b z T : Time}

theorem least {S : Type} {h : History ℤ S} (d : discrete h) (x : ℤ)
    (p : ∃ t, u < t ∧ t ≤ v ∧ switch h x t) :
    ∃ t ≤ v, Seven.nextSwitch h x u t := by
  have f := finite_discrete d x v
  let k := f.toFinset.filter (fun t => u < t)
  obtain ⟨w,uw,wv,change⟩ := p
  have on : k.Nonempty :=
    ⟨w,Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr ⟨wv,change⟩,uw⟩⟩
  have p₀ := Finset.mem_filter.mp (Finset.min'_mem k on)
  have m := f.mem_toFinset.mp p₀.1
  refine ⟨_,m.1,p₀.2,m.2,?_⟩
  intro w lo sw
  rcases le_total v w with after|before
  · exact m.1.trans after
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨f.mem_toFinset.mpr ⟨before,sw⟩,lo⟩)

/-- At a true switch an anchor arbitrarily close on the left selects exactly
this switch, with the printed special case at zero. -/
theorem anchor {S : Type} {h : History ℤ S} {y : ℤ}
    (p : switch h y u) (pos : 0 < a) :
    ∃ w, w ≤ u ∧ u < w+a ∧ (u = 0 ∨ (0 < w ∧ Seven.nextSwitch h y w u)) := by
  rcases p with h₀|⟨v,⟨r,lo,hv⟩,change⟩
  · subst u
    exact ⟨0,le_rfl,by simpa using pos,Or.inl rfl⟩
  have pu := zero_le.trans_lt lo
  obtain ⟨w,after,before⟩ := exists_between (max_lt lo (tsub_lt_self pu pos))
  have rw₀ := (le_max_left _ _).trans_lt after
  have wp := zero_le.trans_lt rw₀
  have close : u < w+a :=
    lt_of_not_ge (fun h₀ => ((le_max_right _ _).trans_lt after).not_ge
      (le_tsub_of_add_le_right h₀))
  refine ⟨w,before.le,close,?_⟩
  refine .inr ⟨wp,before,.inr ⟨v,⟨r,lo,hv⟩,change⟩,?_⟩
  intro q wq jump
  by_contra! qu
  rcases jump with same|⟨l,⟨i,iq,hh⟩,ne⟩
  · exact (wp.trans wq).ne' same
  obtain ⟨d,pd,dq⟩ := exists_between (max_lt iq wq)
  apply ne
  rw [hv q (rw₀.trans wq) qu,←hh d ((le_max_left _ _).trans_lt pd) dq]
  exact (hv d (rw₀.trans ((le_max_right _ _).trans_lt pd)) (dq.trans qu)).symm

/-- A wide guard whose center is within one body of the sender. -/
def nearGuard (j : MachineStage g) (o : ℤ) (a : Time) : Prop :=
  ∃ c, |o-c| ≤ (j.s.next.B:ℤ) ∧ guarded j.r j.h c a true

/-- It covers the sender's own test region. -/
theorem nearGuard.direct (p : nearGuard j o a) : guarded j.r j.h o a false := by
  rintro k hr ⟨y,h,d⟩
  obtain ⟨c,co,held⟩ := p
  refine held _ hr ⟨y,?_,d⟩
  change y ∈ Ten.I j.s.next.B o false at h
  change y ∈ Ten.I j.s.next.B c true
  rw [Ten.in_I] at h ⊢
  rw [abs_le] at co
  simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
  omega

/-- It covers the band of the sender. -/
theorem nearGuard.watch {b v : Time} (p : nearGuard j o a)
    (start : a+3*j.s.high < b+2*j.s.next.high)
    (stop : v+3*j.s.high ≤ a+3*j.s.next.high) : j.protectedBand o a b v := by
  obtain ⟨c,co,held⟩ := p
  exact j.arm_watch held co start stop

/-- One actual hit in the sender band can pay for reanchoring
any nearby pairing on that same sender. The guard is centered on the side of the hit. -/
theorem guard (act : Ten.active j.s.next.high e.a z)
    (site : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*x ∧ 10*x < 10*e.x+31*(j.s.next.B:ℤ))
    (near : j.reach o x)
    (hit : j.h x z ∈ j.L.L.bad)
    (again : Ten.active j.s.next.high a z) : nearGuard j o a := by
  obtain ⟨c,co,left,right⟩ : ∃ c, |o-c| ≤ (j.s.next.B:ℤ) ∧ 10*c ≤ 10*x+j.s.next.B ∧ 10*x < 10*c+11*j.s.next.B := by
    have wide : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
    unfold Stage.reach at near
    by_cases l : x < o
    · exact ⟨o-j.s.next.B,by rw [abs_le]; omega,by omega,by omega⟩
    by_cases m : x < o+(j.s.next.B:ℤ)
    · exact ⟨o,by simp,by omega,by omega⟩
    exact ⟨o+j.s.next.B,by rw [abs_le]; omega,by omega,by omega⟩
  refine ⟨c,co,?_⟩
  intro v live bad
  obtain ⟨y,inside,wrong⟩ := bad
  have marked₀ := (Nineteen.marked_iff j.r j.h y v).mp wrong
  have free : ¬Nineteen.marked j.s j.L j.h x z :=
    fun m => e.wideAt.clear act site.1 site.2 ((marked_iff j.r j.h x z).mpr m)
  have loc : |x-y| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Ten.grip
    change y ∈ Ten.I j.s.next.B c true at inside
    have other := Ten.in_I.mp inside
    simp only [ite_true] at other
    rw [abs_lt];omega
  have link : Ten.link (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.point x z) (Ten.point y v) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) x y ∧
      Ten.within (5*(upper j.s.plan.R (j.s.n+1):ℝ)) (-(z:ℝ)) (-(v:ℝ))
    refine ⟨by rw [abs_lt] at loc; unfold Restore.near; omega,?_⟩
    obtain ⟨l,r⟩ := again
    obtain ⟨p,q⟩ := live
    rw [←NNReal.coe_lt_coe] at l p
    rw [←NNReal.coe_le_coe] at r q
    simp only [Level.high,Level.next] at l r p q
    push_cast at l r p q
    constructor <;> linarith! only [l,r,p,q]
  exact Ten.linkedDeletion _ _ _ _ _ ((Ten.damage_iff ..).mpr hit) free link marked₀
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
