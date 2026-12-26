module

public import Gacs.Paper.Frontier.CradleCapture

/-! A change during a physical ballot spends a real observation. An age can increase by at most one, with no assumption about synchronous inputs. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

open Uniform.Live
variable {d : Bool}

theorem read : ReadGoal := by
  intro p δ r o d a b i studio site t atT x stamp
  have lived (v) (l : v ∈ Set.Icc a t) :=
    (studio.live v ⟨l.1,l.2.trans atT.2⟩ i site).1
  obtain ⟨u,act⟩ := capture r x (fun v e => (lived v e).live)
    (studio.clear i site t ⟨atT.1.le,atT.2⟩) atT.1 stamp
  have last := lived t ⟨atT.1.le,le_rfl⟩
  have m : Mature (atCell r.A ⟨x,u⟩) (lossJ r.s) := by
    have k := max_lt atT.1 act.before
    have prior : Mature (atCell r.A ⟨x,max a u⟩) (lossJ r.s) :=
      lived _ ⟨le_max_left _ _,k.le⟩
    have same : atCell r.A ⟨x,max a u⟩ = atCell r.A ⟨x,u⟩ :=
      congrArg (fun z => (r.cell z).2.core.val) (act.held _ (le_max_right _ _) k)
    exact same ▸ prior
  have call := r.physical _ _ _ act.called
  have paid := debit call m.live last.live m.former last.former
  have first : posAge r x u ≤ posAge r x t := paid.1
  have fee : 132*posAge r x t + (r.data x u).marchWait.val ≤
       132*posAge r x u + (r.data x t).marchWait.val + 1 := paid.2
  have bound : (r.data x t).marchWait.val ≤ 132 := Nat.le_of_lt_succ (r.data x t).marchWait.isLt
  refine ⟨u,act,first,by omega,?_⟩
  intro early
  by_contra! before
  have eq : posAge r x a = posAge r x u := congrArg
    (fun z => (r.cell z).2.core.val.age.val) (act.held _ before atT.1)
  exact (studio.low i site).not_ge (early.trans eq.ge)

end
end Gacs.Paper.Frontier.Cradle.Splice

