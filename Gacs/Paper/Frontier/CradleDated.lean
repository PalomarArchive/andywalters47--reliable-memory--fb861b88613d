module

public import Gacs.Paper.Frontier.CradleWarm

/-! The whole physical strip has passed the vote endpoint, with one hue through all its surviving calls. This does not yet identify any tape digit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen Uniform.Live SelfOrg
variable {p : Design} {δ : ℝ} {r : Stage p δ}

theorem writer {s : Level} {c : Cell s} (base : Twelve.colony x c.toHead = o) :
    ∃ i < s.Q, x = Nineteen.place s o i := by
  obtain ⟨inside,h⟩ := located x c.toHead
  exact ⟨(index c.toHead).toNat,by unfold innerAddr at inside;omega,by
    rw [Nineteen.place,Int.toNat_of_nonneg inside.1,←base]
    exact h⟩

theorem dated : DatedGoal := by
  intro p δ r o x a u t funds cover base old past fee
  obtain ⟨i,site,rfl⟩ := writer base
  have start : a+r.s.high < u := lt_of_le_of_lt
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) past
  have aged := warm funds cover i site old start fee
  have sheets := sheet r funds cover base old (by omega) start fee.le
  have surv (k : ℕ) (loc : k < r.s.Q) : Watched r (pitch r o k) o a u := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have l : u ≤ t := le_self_add.trans fee.le
    exact ⟨(sheets k loc).1,c.short l,fun v h => reads v ⟨h.1,h.2.trans l⟩,
      l.trans (cover k loc).span⟩
  intro k hk
  refine ⟨sheets k hk,?_⟩
  have spread := diffuse (f:=fun q => posAge r (pitch r o q) u) (n:=r.s.Q)
    (fun q h => skew r funds h (surv q (by omega)) (surv _ h) past le_rfl)
    i k site hk
  have size := (stages r.s).1
  have paid := funds.cover
  have reach : 10496*r.s.Q ≤ r.s.U := by
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  unfold Rain.base
  omega

theorem resolve : ResolveGoal := by
  intro p δ R o a u v t b r funds near deadline warm past fee start order low safe room cohort
  have site : 0 < r.s.Q := (by have := (stages r.s).1;omega)
  have surv := sight R near deadline (warm.trans order)
    (safe.trans (add_le_add_left order _))
  obtain ⟨z,_,_,_,_,old|new⟩ := fork r funds site cohort (surv 0 site)
    start low room
  · obtain ⟨w,wind,member⟩ := old
    exact Or.inl ⟨_,w,wind,member⟩
  right
  have cover := sight R near (low.trans deadline) warm (low.trans safe)
  exact ⟨_,dated r funds cover new.2.2.1 new.2.2.2 past fee⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

