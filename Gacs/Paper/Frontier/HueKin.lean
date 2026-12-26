module

public import Gacs.Paper.Frontier.HueTrace
public import Gacs.Paper.Frontier.HueArm
public import Gacs.Paper.S17.FirstBid

/-! §§14.6, 21.3, 21.12. Descent by color. Above the bottom level a cell keeps its color as long as it stands. So a cell of either
color comes from a birth next to a parent of its color, and the parent stands through the birth. Followed back in time this is a
`Trace` through cells of one color. It reaches any earlier date, or it leaves the window. The germ rule is not read. -/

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

/-- An occupied place of color d. -/
def Tinted (r : Stage p δ) (d : Bool) (z : ℤ) (v : Time) : Prop := r.present z v ∧ r.hue (r.h z v) = d

/-- The parent of a birth which is not isolated. It stands on a closed interval that ends with the birth, in the color of the child. -/
theorem birth_parent (r : Stage p δ) (up : r.s.n ≠ 0) {z : ℤ} {u : Time} (late : r.M.P.upper < u)
    (guard : ∀ y, |y-z| ≤ r.M.B → ∀ a ≤ u, Fourteen.guard r.M r.h y a true)
    (born : Ten.birth r.M.L r.h z u) (near : ¬Ten.isolatedBefore r.M.L r.M.B r.h z u) :
    ∃ j, ∃ v < u, ∀ q ∈ Set.Icc v u, Tinted r (r.hue (r.h z u)) (Ten.shift z j r.M.B) q := by
  obtain ⟨j,arm⟩ := (r.creation_source late (guard z (by simp) u le_rfl) born).resolve_right near
  obtain ⟨w,⟨m,mu,span⟩,bid⟩ := arm.1
  obtain ⟨v,mv,vu⟩ := exists_between mu
  have ink := (r.bidRequest bid).2
  have before (q : Time) (lo : v ≤ q) (hi : q < u) : r.h (Ten.shift z j r.M.B) q = w := span q (mv.trans_le lo) hi
  have on (q : Time) (lo : v ≤ q) (hi : q ≤ u) : r.present (Ten.shift z j r.M.B) q := by
    rcases hi.eq_or_lt with e|l
    · rw [e]; exact arm.2
    change r.M.L.present (r.h _ q)
    rw [before q lo l]
    exact bid.1.1
  have dist : |Ten.shift z j r.M.B-z| ≤ r.M.B := by cases j <;> simp [Ten.shift]
  refine ⟨j,v,vu,fun q hq => ⟨on q hq.1 hq.2,?_⟩⟩
  rcases hq.2.eq_or_lt with e|l
  · subst e
    exact ((r.keep_hue up vu.le (fun a _ aq => guard _ dist a aq) on).trans
      (congrArg (fun s => r.hue s) (before v le_rfl vu))).trans ink
  rw [before q hq.1 l]
  exact ink

/-- The life of an occupied place: from a birth after T, or on the whole stretch from T. -/
theorem life (r : Stage p δ) {z : ℤ} {T v : Time} (on : r.present z v) :
    (∀ q ∈ Set.Icc T v, r.present z q) ∨
      ∃ b, T < b ∧ b ≤ v ∧ Ten.birth r.M.L r.h z b ∧ ∀ q, b ≤ q → q ≤ v → r.present z q := by
  by_cases all : ∀ q ∈ Set.Icc T v, r.present z q
  · exact .inl all
  push Not at all
  obtain ⟨a,ha,off⟩ := all
  obtain ⟨b,ab,bv,born,_,span⟩ := last_birth r.ground.regular ha.2 off on
  exact .inr ⟨b,ha.1.trans_lt ab,bv,born,span⟩

variable (r : Stage p δ) {lo hi : ℤ} {T v : Time} {z : ℤ}

/-- Births in the window after T and up to v. -/
def births (lo hi : ℤ) (T v : Time) : Set (ℤ × Time) :=
  {e | e.1 ∈ Set.Icc lo hi ∧ T < e.2 ∧ e.2 ≤ v ∧ Ten.birth r.M.L r.h e.1 e.2}

theorem births_finite : (births r lo hi T v).Finite := by
  have sub : births r lo hi T v ⊆ ⋃ y ∈ Set.Icc lo hi, (fun u => (y,u)) '' {u | u ≤ v ∧ switch r.h y u} := by
    rintro ⟨y,u⟩ ⟨site,_,uv,born⟩
    obtain ⟨w,left,off⟩ := born.2
    refine Set.mem_biUnion site ⟨u,⟨uv,.inr ⟨w,left,fun e => off ?_⟩⟩,rfl⟩
    exact e ▸ born.1
  exact ((Set.finite_Icc lo hi).biUnion fun y _ => (r.ground.regular.finite y v).image _).subset sub

/-- Every occupied place in the window has a trace through its own color, back to T or out of the window. -/
theorem kin (up : r.s.n ≠ 0) (late : r.M.P.upper ≤ T) {V : Time}
    (guard : ∀ y, lo-r.M.B ≤ y → y ≤ hi+r.M.B → ∀ a ≤ V, Fourteen.guard r.M r.h y a true)
    (near : ∀ y ∈ Set.Icc lo hi, ∀ u, T < u → u ≤ V → ¬Ten.isolatedBefore r.M.L r.M.B r.h y u)
    (site : z ∈ Set.Icc lo hi) (le : T ≤ v) (vV : v ≤ V) (on : r.present z v) :
    ∃ w c, T ≤ c ∧ Trace (Tinted r (r.hue (r.h z v))) r.M.B z v w c ∧ (c = T ∨ w ∉ Set.Icc lo hi) := by
  suffices ∀ n : ℕ, ∀ z ∈ Set.Icc lo hi, ∀ v, T ≤ v → v ≤ V → r.present z v → (births r lo hi T v).ncard ≤ n →
      ∃ w c, T ≤ c ∧ Trace (Tinted r (r.hue (r.h z v))) r.M.B z v w c ∧ (c = T ∨ w ∉ Set.Icc lo hi) from
    this _ z site v le vV on le_rfl
  have wide (y : ℤ) (hy : y ∈ Set.Icc lo hi) (a : Time) (ha : a ≤ V) : Fourteen.guard r.M r.h y a true :=
    guard y (by have := hy.1; omega) (by have := hy.2; omega) a ha
  intro n
  induction n with
  | zero =>
    intro z site v le vV on few
    rcases life r on with all|⟨b,Tb,bv,born,_⟩
    · refine ⟨z,T,le_rfl,.stay le fun q hq => ⟨all q hq,?_⟩,.inl rfl⟩
      exact (r.keep_hue up hq.2 (fun a _ av => wide z site a (av.trans vV))
        fun a qa av => all a ⟨hq.1.trans qa,av⟩).symm
    have none := (Set.ncard_eq_zero (births_finite r)).mp (Nat.le_zero.mp few)
    exact absurd (show (z,b) ∈ births r lo hi T v from ⟨site,Tb,bv,born⟩) (by rw [none]; simp)
  | succ n ih =>
    intro z site v le vV on few
    rcases life r on with all|⟨b,Tb,bv,born,span⟩
    · refine ⟨z,T,le_rfl,.stay le fun q hq => ⟨all q hq,?_⟩,.inl rfl⟩
      exact (r.keep_hue up hq.2 (fun a _ av => wide z site a (av.trans vV))
        fun a qa av => all a ⟨hq.1.trans qa,av⟩).symm
    have own (q : Time) (bq : b ≤ q) (qv : q ≤ v) : Tinted r (r.hue (r.h z v)) z q :=
      ⟨span q bq qv,(r.keep_hue up qv (fun a _ av => wide z site a (av.trans vV))
        fun a qa av => span a (bq.trans qa) av).symm⟩
    have bV := bv.trans vV
    obtain ⟨j,m,mb,stand⟩ := birth_parent r up (late.trans_lt Tb) (fun y hy a ab => guard y
      (by rw [abs_le] at hy; have := site.1; omega) (by rw [abs_le] at hy; have := site.2; omega) a (ab.trans bV))
      born (near z site b Tb bV)
    rw [(own b le_rfl bv).2] at stand
    have next : Ten.shift z j r.M.B = z+r.M.B ∨ Ten.shift z j r.M.B = z-r.M.B := by cases j <;> simp [Ten.shift]
    obtain ⟨q,hq,qb⟩ := exists_between (max_lt mb Tb)
    have mq := (le_max_left _ _).trans hq.le
    have Tq := (le_max_right _ _).trans hq.le
    by_cases inn : Ten.shift z j r.M.B ∈ Set.Icc lo hi
    swap
    · exact ⟨_,b,Tb.le,.step bv (fun a ha => own a ha.1 ha.2) next (.stay le_rfl fun a ha => by
        rw [show a = b from le_antisymm ha.2 ha.1]; exact stand b ⟨mb.le,le_rfl⟩),.inr inn⟩
    have old := stand q ⟨mq,qb.le⟩
    have fewer : (births r lo hi T q).ncard ≤ n := by
      have strict : births r lo hi T q ⊂ births r lo hi T v := by
        refine ⟨fun e he => ⟨he.1,he.2.1,he.2.2.1.trans (qb.le.trans bv),he.2.2.2⟩,fun all => ?_⟩
        exact (all (show (z,b) ∈ births r lo hi T v from ⟨site,Tb,bv,born⟩)).2.2.1.not_gt qb
      have := Set.ncard_lt_ncard strict (births_finite r)
      omega
    obtain ⟨w,c,Tc,path,ends⟩ := ih _ inn q Tq (qb.le.trans bV) old.1 fewer
    rw [old.2] at path
    exact ⟨w,c,Tc,.step bv (fun a ha => own a ha.1 ha.2) next
      ((Trace.stay qb.le fun a ha => stand a ⟨mq.trans ha.1,ha.2⟩).append path),ends⟩

#print axioms birth_parent
#print axioms kin
end
end Gacs.Paper.Frontier.Cradle.Splice
