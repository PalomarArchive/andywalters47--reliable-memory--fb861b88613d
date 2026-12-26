module

public import Estuary23.PayTime

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x : ℤ}
  {s t u v a b z T : Time} {d : Bool}

def signaled (j : MachineStage g) (e : j.New) (d : Bool) (l : j.U.S) :=
  j.U.L.present l ∧ l ∉ j.U.L.latent ∧ (l.2.1.req (!d)).on = true ∧
  l.2.1.core.val.color = e.read.2.1.core.val.color

/-- Only if a real transition intervenes. The same sender is required
on its entire old part. At the exact birth time occupancy suffices. -/
def onNext (j : MachineStage g) (e : j.New) (o : ℤ) (d : Bool) (T : Time) :=
  ∀ k : j.Task, k.x = o → k.u ≤ T → T < k.v → k.v ≤ e.v →
    nearGuard j o k.a →
    (∀ t ∈ Set.Icc k.u T, decoded j.r j.h o t = decoded j.r j.h o T) →
    j.U.L.present (decoded j.r j.h o k.v) ∧
      (k.v < e.v → signaled j e d (decoded j.r j.h o k.v))

variable (p : Charge j e o T x z)
include p

theorem Charge.unique (after : T < t)
    (live : j.U.L.present (decoded j.r j.h o t))
    (change : switch (decoded j.r j.h) o t) :
    ∀ q, t < q → q ≤ e.v → ¬switch (decoded j.r j.h) o q := by
  intro q first stop shift
  have grid := decoded_grid j.r j.h j.gridline
  obtain ⟨b,cap,next⟩ := least (u:=t) (v:=e.v) grid o ⟨q,first,stop,shift⟩
  obtain ⟨k,place,time,date,_⟩ := p.task change live (first.le.trans stop)
    (after.le.trans le_self_add) next cap
  have lower := p.paid.through _ _ _ _ k.openAt k.event rfl
  change k.u+j.s.next.low ≤ k.v at lower
  rw [time,date] at lower
  have ratio := (limits j.s.next).2.2.2.2
  have pos := (limits j.s.next).2.2.1
  have width := p.budget
  rify at lower cap ratio pos after width
  linarith only [lower,cap,ratio,pos,after,width]

theorem Charge.result (r : o = Ten.shift e.x d j.s.next.B)
    (live : signaled j e d (decoded j.r j.h o T)) (pay : onNext j e o d T) :
    (∃ l, Newborn.ArmAt j e (d,l)) ∧ standing j.r j.h o e.v := by
  have grid := decoded_grid j.r j.h j.gridline
  have constant (t : Time) (dry : ∀ q, t < q → q ≤ e.v → ¬switch (decoded j.r j.h) o q) :
      ∀ q, t ≤ q → q ≤ e.v → decoded j.r j.h o q = decoded j.r j.h o t := by
    intro s left stop
    by_contra bad
    obtain ⟨q,k,h,yes⟩ := change_between (right_discrete grid) left bad
    exact dry _ k (h.trans stop) yes
  have finish (w : Time) (before : w < e.v)
      (flag : signaled j e d (decoded j.r j.h o w))
      (hold : ∀ t, w < t → t < e.v → decoded j.r j.h o t = decoded j.r j.h o w)
      (here : j.U.L.present (decoded j.r j.h o e.v)) :
      (∃ l, Newborn.ArmAt j e (d,l)) ∧ standing j.r j.h o e.v := by
    refine ⟨⟨_,?_,flag.2.1,flag.2.2.1,flag.2.2.2,w,before,?_⟩,(Twenty.covered j.r j.h j.gridline).mpr here⟩
    · exact fun bad => flag.1 (j.U.L.holes bad)
    intro t a b
    have eq := hold t a b
    have occ := (Twenty.covered j.r j.h j.gridline).mpr
      (show j.U.L.present (decoded j.r j.h o t) from (congrArg j.U.L.present eq).mpr flag.1)
    obtain ⟨v,actual⟩ := occ
    have same := (Twenty.seen j.r j.h j.gridline actual).2
    change shows j.r j.h (Ten.shift e.x d j.s.next.B) t _
    rw [← r]
    exact (congrArg (shows j.r j.h o t) (same.symm.trans eq)).mp actual
  by_cases has : ∃ t, T < t ∧ t ≤ e.v ∧ switch (decoded j.r j.h) o t
  · obtain ⟨q,last,next⟩ := least grid o has
    obtain ⟨u,lo,change,same,old⟩ := Thirteen.latest (right_discrete grid) (finite_discrete grid) o T
    have oldValue (t : Time) (low : u ≤ t) (endAt : t ≤ T) :
        decoded j.r j.h o t = decoded j.r j.h o T := by
      rw [same]
      by_contra bad
      obtain ⟨m,l,h,on⟩ := change_between (right_discrete grid) low bad
      exact l.not_ge (old m (h.trans endAt) on)
    have original : Seven.nextSwitch (decoded j.r j.h) o u q := by
      refine ⟨lo.trans_lt next.1,next.2.1,?_⟩
      intro t start on
      exact next.2.2 t (lt_of_not_ge fun z => start.not_ge (old t z on)) on
    have small := p.timely live.1 lo oldValue
    have present : j.U.L.present (decoded j.r j.h o u) := (congrArg j.U.L.present same).mp live.1
    obtain ⟨k,site,date,changeAt,wide⟩ := p.task change present (lo.trans p.recent.le) small original last
    have answer := pay k site (date.le.trans lo) (next.1.trans_eq changeAt.symm)
      (changeAt.le.trans last) wide (fun t h => oldValue t (date.ge.trans h.1) h.2)
    rw [changeAt] at answer
    rcases last.eq_or_lt with eq|lt
    · rw [eq] at answer next
      exact finish T p.recent live (fun t a b => by
        by_contra bad
        obtain ⟨m,l,h,on⟩ := change_between (right_discrete grid) a.le bad
        exact b.not_ge ((next.2.2 _ l on).trans h)) answer.1
    have stay := constant q (p.unique next.1 answer.1 next.2.1)
    exact finish q lt (answer.2 lt) (fun t a b => stay t a.le b.le)
      ((congrArg j.U.L.present (stay _ lt.le le_rfl)).mpr answer.1)
  push Not at has
  have stay := constant T has
  exact finish T p.recent live (fun t a b => stay t a.le b.le)
    ((congrArg j.U.L.present (stay _ p.recent.le le_rfl)).mpr live.1)

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
