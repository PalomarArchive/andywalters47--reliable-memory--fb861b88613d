module

public import Gacs.Paper.Frontier.HueCall

/-! §21.12. The physical source of a first cell of a new colour. It is an
adjacent occupied cell that was copied, an adjacent issuer, or an isolated birth.
Nothing here reads the germ rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- One occupied call on an occupied cell: the colour is kept, or the cell was
latent and has copied an adjacent occupied neighbour. -/
theorem call_hue (r : Stage p δ) {z : ℤ} {v u : Time}
    (step : Follows (r.inputAt z v) (r.data z u))
    (old : r.present z v) (new : r.present z u) :
    r.hue (r.h z u) = r.hue (r.h z v) ∨
      (r.data z v).kind = .latent ∧ ∃ j, r.present (Ten.shift z j r.M.B) v ∧
        r.hue (r.h z u) = r.hue (r.h (Ten.shift z j r.M.B) v) := by
  have on : (r.inputAt z v).center.2.kind ≠ .vac := (p.present _ _).mp old
  have out : (r.data z u).kind ≠ .vac := (p.present _ _).mp new
  by_cases lat : (r.inputAt z v).center.2.kind = .latent
  swap
  · exact .inl (step.live_hue ⟨on,lat⟩ out)
  have wake := change_latent _ step.clean lat
  have ink := congrArg Head.color (step.head out)
  have kind : (change (r.inputAt z v)).kind ≠ .vac := step.kind ▸ out
  rcases wake_hue wake kind with same | ⟨j,adj,same⟩
  · exact .inl (ink.trans same)
  obtain ⟨there,eq⟩ := Stage.nearby (j:=r) adj
  refine .inr ⟨lat,j,there,(ink.trans same).trans ?_⟩
  exact congrArg (fun d => d.core.val.color) eq

/-- The source of a first cell of a wrong colour, strictly before it. -/
theorem first_source (r : Stage p δ) {z : ℤ} {u : Time} {c : Bool}
    (guard : Fourteen.guard r.M r.h z u true)
    (dated : r.n = 0 ∨ r.M.P.upper < u) (positive : 0 < u) (here : r.present z u) (bad : r.hue (r.h z u) ≠ c)
    (past : ∀ v < u, r.present z v → r.hue (r.h z v) = c) :
    (∃ j, ∃ v < u, u < v+r.M.P.upper ∧ (r.data z v).kind = .latent ∧
        r.present (Ten.shift z j r.M.B) v ∧
        r.hue (r.h (Ten.shift z j r.M.B) v) ≠ c) ∨
    (Ten.birth r.M.L r.h z u ∧
      ((∃ j, Ten.byArm r.M.L r.M.Tr r.M.B r.h z r.M.P.lower u j ∧
          ∃ v < u, ∀ q, v ≤ q → q < u → r.present (Ten.shift z j r.M.B) q ∧
            (r.data (Ten.shift z j r.M.B) q).kind ≠ .latent ∧
            ((r.issuer.fields (r.h (Ten.shift z j r.M.B) q)).creating (!j) = true) ∧
            r.hue (r.h (Ten.shift z j r.M.B) q) ≠ c) ∨
        Ten.isolatedBefore r.M.L r.M.B r.h z u)) := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨a,au,tick,same,_⟩ := Thirteen.latest reg.right reg.finite z u
  have now : a = u := by
    refine le_antisymm au (not_lt.mp fun lt => bad ?_)
    rw [same]
    refine past a lt ?_
    change r.M.L.present (r.h z a)
    rw [←same]
    exact here
  subst now
  obtain ⟨q,sq,next,_⟩ := Thirteen.prior reg.finite positive tick
  by_cases on : r.present z q
  · left
    obtain ⟨v,_,lag,near,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite
      sq next on guard
    change r.h z v = r.h z q at seen
    have pos := r.M.P.pos
    have va : v < a := (lt_add_of_pos_right _ (by positivity : 0 < r.M.P.lower/4)).trans_le lag
    have read : r.present z v := by
      change r.M.L.present (r.h z v)
      rw [seen]
      exact on
    have old := past v va read
    rcases call_hue r (r.physical _ _ _ act) read here with keep | ⟨lat,j,there,copy⟩
    · exact (bad (keep.trans old)).elim
    exact ⟨j,v,va,near,lat,there,fun e => bad (copy.trans e)⟩
  right
  have born : Ten.birth r.M.L r.h z a := by
    refine ⟨here,r.h z q,⟨q,next.1,fun t qt ta => ?_⟩,on⟩
    by_contra diff
    obtain ⟨w,qw,wt,sw⟩ := Thirteen.change_between reg.right qt.le diff
    exact (next.2.2 w qw sw).not_gt (wt.trans_lt ta)
  refine ⟨born,?_⟩
  have late : r.M.P.upper < a := by
    rcases dated with floor | after
    · by_contra early
      exact Stage.noFirstPhysicalBirth floor z a (not_lt.mp early) born
    exact after
  rcases r.creation_source late guard born with ⟨j,arm⟩ | alone
  swap
  · exact .inr alone
  left
  refine ⟨j,arm,?_⟩
  obtain ⟨w,⟨m,ma,span⟩,bid⟩ := arm.1
  obtain ⟨v,mv,va⟩ := exists_between ma
  obtain ⟨ask,ink⟩ := r.bidRequest bid
  refine ⟨v,va,fun t vt ta => ?_⟩
  have eq : r.h (Ten.shift z j r.M.B) t = w := span t (mv.trans_le vt) ta
  refine ⟨?_,?_,?_,?_⟩
  · change r.M.L.present (r.h _ t)
    rw [eq]
    exact bid.1.1
  · intro lat
    apply bid.1.2
    rw [←eq]
    exact (p.latent_iff r.n _).mpr lat
  · rw [eq]
    exact ask
  rw [eq,ink]
  exact bad

/-- The start date of a level is past its first upper period, except on the floor. -/
theorem start_dated (r : Stage p δ) {u : Time} (after : (start p.plan r.n:Time) < u) :
    r.n = 0 ∨ r.M.P.upper < u := by
  by_cases nz : r.n = 0
  · exact .inl nz
  right
  refine lt_of_le_of_lt ?_ after
  change (Eleven.upper p.plan.R r.n:Time) ≤ _
  apply Nat.cast_le.mpr
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [eq,start_next]
  norm_num [C₂,Twelve.span₀];omega

/-- The whole wide strip is free of damage at the lower level up to the date. -/
theorem strip_guard (R : Rise p δ) {z : ℤ} {u : Time}
    (near : |z-R.x| ≤ 5400*Lift21.big p.plan R.n) (date : byStart R u) :
    ∀ v ≤ u, Fourteen.guard (lower R).M (lower R).h z v true := by
  have centre : |R.x-R.x| ≤ 207*Lift21.big p.plan R.n := by
    rw [sub_self,abs_zero]; positivity
  refine blanket R centre date z ?_
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = (lower R).s.next.B := by
    exact_mod_cast (limits (lower R).s).1.symm
  change |z-R.x| ≤ 5400*((lower R).s.next.B:ℤ) at near
  change |z-R.x| ≤ ((5400*(lower R).s.Q:ℕ):ℤ)*((lower R).s.B:ℤ)
  rw [←ratio] at near
  push_cast
  linarith

/-- At a first wrong cell beyond the padded hole every adjacent source which is
itself beyond the hole is excluded, so the source is at the rim, the birth is
isolated, or the source is wrong inside the hole. -/
theorem first_edge (R : Rise p δ) {P l h z : ℤ} {u : Time}
    (at' : z ∈ beyond R P l h) (after : (start p.plan R.n:Time) < u) (date : byStart R u)
    (here : (lower R).present z u)
    (past : ∀ w ∈ beyond R P l h, ∀ v < u, (lower R).present w v →
      (lower R).hue ((lower R).h w v) = R.m.msg 0)
    (bad : (lower R).hue ((lower R).h z u) ≠ R.m.msg 0) :
    (∃ j, Ten.shift z j (lower R).M.B ∉ beyond R P l h ∧ ∃ v < u,
      (lower R).present (Ten.shift z j (lower R).M.B) v ∧
      (lower R).hue ((lower R).h (Ten.shift z j (lower R).M.B) v) ≠ R.m.msg 0) ∨
    (Ten.birth (lower R).M.L (lower R).h z u ∧
      Ten.isolatedBefore (lower R).M.L (lower R).M.B (lower R).h z u) := by
  have guard := strip_guard R (at'.1.trans (by have : 0 ≤ (Lift21.big p.plan R.n:ℤ) := by positivity
                                               omega)) date u le_rfl
  rcases first_source (lower R) guard (start_dated (lower R) after) (zero_le.trans_lt after)
    here bad (fun v vu on => past z at' v vu on) with
    ⟨j,v,vu,_,_,there,ink⟩ | ⟨born,⟨j,_,v,vu,all⟩ | alone⟩
  · exact .inl ⟨j,fun inn => ink (past _ inn v vu there),v,vu,there,ink⟩
  · obtain ⟨there,_,_,ink⟩ := all v le_rfl vu
    exact .inl ⟨j,fun inn => ink (past _ inn v vu there),v,vu,there,ink⟩
  exact .inr ⟨born,alone⟩

#print axioms call_hue
#print axioms first_edge
#print axioms first_source
end
end Gacs.Paper.Frontier.Cradle.Splice
