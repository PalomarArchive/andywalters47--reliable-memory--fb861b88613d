module

public import Gacs.Paper.Gap15.StripTest

/-! G, §15.16. Recover every payer from its latest physical member life and the correct earlier sweep. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}
variable {x : ℤ} {u v t : Time} {m i : ℕ} {d : Protocol p}
namespace Boundary

/-- Earlier position in the sweep at which the sender was
read. Distances in the geometry are physical coordinates. -/
def occupiedAt (b : Boundary p n) (x : ℤ) (t : Time) :=
  ∃ i ≤ n, mesh s (b.bay 0 i) x ∧ b.time i ≤ t ∧ t ≤ b.time (i+1)

namespace Observations
variable (c : b.Observations)

include c in
/-- The left payer was already behind the moving boundary
at the read itself. Recover the correct earlier sweep, even
when the primary boundary later revisited this position. -/
theorem earlier (e : i ≤ n) (y : mesh s (b.bay 0 i) x)
    (before : (b.beforeEnd e).crossedAt x < u) (late : u < b.time (i+1))
    (past : (b.strip healSpan).l < x - s.B) :
    b.occupiedAt (x-s.B) u := by
  let t := b.beforeEnd e
  have q := c.exit.test i e
  have d := q.sweep.stamp _ y
  have z : t.time 0 ≤ u := d.1.trans before.le
  obtain ⟨j,g,l,r⟩ := t.locate z late
  have f := t.within (o := 0) le_rfl y
  have old : x < b.site j := t.further f.1 f.2 g before r
  have base : (b.strip 0).l ≤ (b.strip healSpan).l := by simp [strip]; positivity
  have w : (s.B:ℤ) ∣ b.site i - x := y.2
  have v : (s.B:ℤ) ∣ b.site j - x := by
    rw [show b.site j-x = (b.site j-b.site i)+(b.site i-x) by omega]
    exact dvd_add (b.aligned i j) w
  refine ⟨j,g.trans e,⟨⟨base.trans_lt past,show x-s.B < b.site j by omega⟩,?_⟩,l,r.le⟩
  change (s.B:ℤ) ∣ b.site j - (x-s.B)
  rw [←sub_add]
  exact dvd_add v (dvd_refl _)

/-- Data recovered from the latest grant. Its matching
lifetime, emitter and current read are on the same history. -/
structure Grant (b : Boundary p n) (x : ℤ) (t u v : Time) : Prop where
  birth : u+s.low/4 ≤ v
  now : v ≤ t
  payer : belonging A (b.baseHere 0) (x-s.B) u
  active : offersAt p (x-s.B) u
  debit : loadAt p ⟨x,v⟩ = loadAt p ⟨x-s.B,u⟩+1
  whereAt : (b.strip healSpan).l < x-s.B → b.occupiedAt (x-s.B) u
  initial : b.time 0 ≤ v
  start : switch A.h x v
  came : Ingress A x u v false
  life : ∀ f ∈ Set.Icc v t, belonging A (b.baseHere 0) x f
  atTime : ∃ i ≤ n, mesh s (b.bay 0 i) x ∧ t ≤ b.time (i+1)
  ground : Ground A
  guards : ∀ z ∈ Set.Ioc v t, switch A.h x z → Fourteen.guard A.M A.h x z true

include c in
/-- Recover a grant and its full lifetime, independently
of any choice of the 14.22 clearance schedule. -/
theorem grant (d : Protocol p) (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (loc : inside (b.strip healSpan) x) (e : b.occupiedAt x t)
    (k : belonging A (b.baseHere 0) x t) :
    ∃ u v, Grant b x t u v := by
  obtain ⟨i,hi,h,l,r⟩ := e
  have q := c.exit.test i hi
  have a := b.behind (l := hi) q h l
  have late := r.trans (b.time_mono le_rfl (Nat.succ_le_succ hi))
  obtain ⟨u,v,j,y,lag,now,_,sw,ingress,all⟩ :=
    q.sweep.grant d.table h a.2 r k c.rival.orders c.rival.ready
      (c.halo' hi) (within_split (late.trans c.exit.limit))
      (d.table.budget.safeAge (Nat.le_add_right _ _))
  have young := (lt_add_of_pos_right _ (quarter_pos s)).trans_le lag
  have first := all _ ⟨le_rfl,now⟩
  obtain ⟨rfl,pa,act,load⟩ :=
    ingress.leftGrant d q.width first (c.ordinary start loc first.1).1
  refine ⟨u,v,lag,now,pa,act,load,c.earlier hi h y (young.trans_le (now.trans r)),
    (q.sweep.stamp _ h).1.trans (y.trans young).le,sw,ingress,all,⟨i,hi,h,r⟩,q.ground,?_⟩
  intro z f e
  exact (q.sweep.clean _ h _ ⟨(y.trans young).trans f.1,f.2.trans r⟩ e).2
end Observations

namespace StripTest
variable (c : b.StripTest d)

/-- In the instantaneous case, an interrupted lifetime is
the only alternative to a preserved donor count. -/
structure Source (b : Boundary p n) (x : ℤ) (t u v : Time) : Prop extends Observations.Grant b x t u v where
  current : offersAt p x t → loadAt p ⟨x,t⟩ = loadAt p ⟨x,v⟩ ∨ b.resupply

include c in
/-- Trace one life, including the only alternative in which
its own healing count may have been cleared before re-use. -/
theorem payer (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (loc : inside (b.strip healSpan) x) (e : b.occupiedAt x t)
    (k : belonging A (b.baseHere 0) x t) :
    ∃ u v, Source b x t u v := by
  obtain ⟨u,v,g⟩ := c.toObservations.grant d start loc e k
  obtain ⟨i,hi,mesh',endAt⟩ := g.atTime
  have r : Resident p x v t :=
    ⟨g.ground,c.control,g.start,fun _ f => (g.life _ f).2,g.guards⟩
  exact ⟨u,v,g,c.intact start hi loc mesh' g.initial g.now endAt r g.life⟩
end StripTest
end Boundary

end
end Gacs.Paper.Gap15
