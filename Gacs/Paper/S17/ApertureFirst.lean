module

public import Gacs.Paper.S17.ApertureSafe

/-! §17.2. Stop at the earliest physical loss in the finite strip, even across a common switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- Prefix retention only covers the unreserved interval.
No condition on the exposed old faces is hidden here. -/
def stays (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) :=
  ∀ k, r.L ≤ k → k < r.R →
    ∀ c, a ≤ c → c ≤ b → member j.A (Seventeen.baseAt j.A x k) c →
    ∀ t, c ≤ t → t ≤ b → member j.A (Seventeen.baseAt j.A x k) t

/-- Any missing retention supplies a physical first loss,
including simultaneous losses of different sites. -/
theorem losing (bad : ¬stays j x r a b) :
    ∃ t ∈ Set.Ioc a b, ∃ k, r.L ≤ k ∧ k < r.R ∧ switch j.A.h (Seventeen.baseAt j.A x k) t ∧
    ¬member j.A (Seventeen.baseAt j.A x k) t ∧
    (∃ c, a ≤ c ∧ c < t ∧ ∀ u ∈ Set.Ico c t, member j.A (Seventeen.baseAt j.A x k) u) ∧
    ∀ v, v < t → stays j x r a v := by
  let C := fun t => ∃ k, r.L ≤ k ∧ k < r.R ∧ switch j.A.h (Seventeen.baseAt j.A x k) t ∧
    ¬member j.A (Seventeen.baseAt j.A x k) t ∧
    ∃ c, a ≤ c ∧ c < t ∧ ∀ u ∈ Set.Ico c t, member j.A (Seventeen.baseAt j.A x k) u
  have edge (v) (bad : ¬stays j x r a v) : ∃ t ∈ Set.Ioc a v, C t := by
    unfold stays at bad
    push Not at bad
    obtain ⟨k,l,h,c,ac,_,live,t,ct,tv,gone⟩ := bad
    obtain ⟨w,cw,wt,sw,out,all⟩ := firstExit (x:=Seventeen.baseAt j.A x k)
      (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite
      ct live gone
    exact ⟨w,⟨ac.trans_lt cw,wt.trans tv⟩,k,l,h,sw,out,c,ac,cw,fun _ p => all _ p.1 p.2⟩
  let D := {t | t ∈ Set.Ioc a b ∧ C t}
  have F : D.Finite := by
    apply ((Set.finite_Ico r.L r.R).biUnion
      (fun k _ => j.ground.regular.finite (Seventeen.baseAt j.A x k) b)).subset
    rintro t ⟨z,k,l,h,sw,_⟩
    exact Set.mem_iUnion₂.mpr ⟨k,⟨l,h⟩,z.2,sw⟩
  obtain ⟨u,time,hit⟩ := edge b bad
  have start : F.toFinset.Nonempty := ⟨u,F.mem_toFinset.mpr ⟨time,hit⟩⟩
  obtain ⟨loc,k,l,h,sw,out,old⟩ := F.mem_toFinset.mp (Finset.min'_mem _ start)
  refine ⟨_,loc,k,l,h,sw,out,old,?_⟩
  intro v e
  by_contra n
  obtain ⟨w,z,q⟩ := edge v n
  exact e.not_ge ((Finset.min'_le _ _ (F.mem_toFinset.mpr
    ⟨⟨z.1,z.2.trans (e.le.trans loc.2)⟩,q⟩)).trans z.2)
end Chain
end Stage

end
end Gacs.Paper.Frontier
