module

public import Gacs.Paper.Time19.Signal

/-! The actual first upper switch enables the first lower precursor.
All earlier tests fail either on the observed upper word or on a
present address-zero letter. The final upper Rand bit is not inspected
by that test. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {n i j : ℕ} {x : ℤ} {a u v t : Time}
    {w : Sample p.base} {δ : ℝ} {m : Trial p.base δ}

variable (safe : protectedReads (p.reader n) (p.history n w))
    (guard : SelfOrg.guarded p.orbit m (n+1) x a w u v)
include guard safe

theorem upright (lo : a ≤ t) (hi : t ≤ u) :
    watch p.qread (n+1) w x t = p.history (n+1) w x t :=
  atReading (p.reader n) (p.history n w) safe (x:=x) (a:=a) guard.1 lo
    (hi.trans (guard.2.1.2.2.1.1.le.trans guard.2.1.2.2.2))

theorem woke : entered p n x a w u := by
  have high := (Twenty.first (p.reader n) (p.history n w) (x:=x) (a:=a) (u:=u) (v:=v)
    guard.2.1).1
  unfold entered
  dsimp only
  have g' := guard.2.1.1
  split at g'
  · rename_i h
    refine .inl ⟨h.1,?_⟩
    rw [upright safe guard h.1.le zero_le]
    exact h.2
  have step : Seven.nextSwitch (decoded (p.reader n) (p.history n w)) x a u := g'
  rcases step.2.1 with z|⟨s,old,changed⟩
  · exact ((zero_le.trans_lt step.1).ne z.symm).elim
  refine .inr ?_
  rw [upright safe guard high le_rfl, upright safe guard le_rfl high]
  intro same
  exact changed (same.trans (left_unique
    (Twenty.unchanged (p.reader n) (p.history n w) (grid p.qread w n) step) old))

theorem pastEntry (lo : a ≤ t) (enter : entered p n x a w t) : u ≤ t := by
  by_contra! lt
  have g' := guard.2.1.1
  split at g'
  · exact lt.not_ge (g'.le.trans zero_le)
  rename_i absent
  rcases enter with z|ne
  · refine absent ⟨z.1,?_⟩
    have e := upright safe guard z.1.le (zero_le.trans lo |>.trans lt.le)
    change (p.floor (n+1)).L.present (p.history (n+1) w x 0)
    rw [←e]
    exact z.2
  apply ne
  rw [upright safe guard lo lt.le,upright safe guard le_rfl (lo.trans lt.le)]
  exact Fourteen.throughout (right_discrete (grid p.qread w (n+1))) g' lo lt

variable (e : Precursor p n x a u w j)
include e
theorem attained : firing p n x a w (j+delay p.plan n) := by
  have dt : u ≤ j := by
    have b := e.paid
    rw [Nat.cast_add] at b
    exact le_of_add_le_add_right (b.trans (add_le_add_right (delayPaid p.plan n) _))
  have start := (Twenty.first (p.reader n) (p.history n w) (x:=x) (a:=a) (u:=u) (v:=v)
    guard.2.1).1
  exact signal.mpr ⟨e.date,j,rfl,(gateOn (x:=x) (p:=p) (n:=n) (w:=w)
    (e.present j dt le_rfl)).mpr e.on,u,start,e.paid,woke safe guard⟩

theorem earliest (got : firing p n x a w i) : j+delay p.plan n ≤ i := by
  obtain ⟨_,k,rfl,y,t,lo,hi,z⟩ := signal.mp got
  have act := pastEntry safe guard lo z
  rw [Nat.cast_add] at hi
  have before : u ≤ k := act.trans (le_of_add_le_add_right
    (hi.trans (add_le_add_right (delayPaid p.plan n) _)))
  by_contra! h
  have le : k < j := by omega
  exact e.first k before le ((gateOn (p:=p) (n:=n) (w:=w) (x:=x)
    (e.present k before le.le)).mp y)

theorem selected : (chooseFor p n x a).when w = (j+delay p.plan n:ℕ) := by
  have pick := attained safe guard e
  obtain ⟨k,got,atK,first⟩ := actualHit n a (area p.plan n x)
    (trigger p n x a) w ⟨_,pick⟩
  have h := le_antisymm (first _ pick) (earliest safe guard e got)
  exact atK.trans (congrArg Nat.cast h)

omit guard safe e in
theorem fromSource : FromSource := by
  intro valid src g m n x a
  dsimp only
  intro w allowed u v start
  obtain ⟨j,now,paid⟩ := src g m n x a w allowed u v start
  have atJ : (sampler g m n x a).when w = (j+delay (installed g).plan n:ℕ) :=
    selected (valid g m n x a w allowed) start now
  rw [atJ]
  exact paid

end
end Gacs.Paper.Frontier.Time19
