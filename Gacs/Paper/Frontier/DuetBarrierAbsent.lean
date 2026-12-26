module

public import Gacs.Paper.Frontier.DuetBarrierStop

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- Use the beginning of the final *vacant interval*, not just
the last switch: distinct letters may both describe vacancies. -/
theorem absent (old : (j.data x w).kind.live) (date : w ≤ q)
    (hole : (j.data x q).kind = .vac) :
    ∃ v, w < v ∧ v ≤ q ∧ ∃ loss : j.Loss x v, loss.y = x ∧
      ∀ z ∈ Set.Icc v q, (j.data x z).kind = .vac := by
  let p := Assembly.receiver.design g
  have alive : j.present x w := (p.present _ _).mpr old.1
  have absent : ¬j.present x q := fun c => (p.present _ _).mp c hole
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  let A := {v | (v ≤ q ∧ switch j.h x v) ∧ ∀ z ∈ Set.Icc v q, ¬j.present x z}
  have fin : A.Finite := (reg.finite x q).subset (fun _ h => h.1)
  obtain ⟨s,sq,sw,eq,last⟩ := latest reg.right reg.finite x q
  have nonempty : fin.toFinset.Nonempty := by
    refine ⟨s,fin.mem_toFinset.mpr ⟨⟨sq,sw⟩,?_⟩⟩
    intro z r on
    have same : j.h x z = j.h x s := by
      by_contra diff
      obtain ⟨m,l,h,k⟩ := change_between reg.right r.1 diff
      exact l.not_ge (last m (h.trans r.2) k)
    apply absent
    unfold Stage.present at *
    rwa [eq,←same]
  let v := fin.toFinset.min' nonempty
  have e : v ∈ A := fin.mem_toFinset.mp (Finset.min'_mem _ _)
  have wv := lt_of_not_ge (fun z => e.2 w ⟨z,date⟩ alive)
  obtain ⟨b,stamp,event,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt wv) e.1.2
  have pre : j.present x b := by
    by_contra gone
    have hit : b ∈ A := by
      refine ⟨⟨event.1.le.trans e.1.1,stamp⟩,?_⟩
      intro z r on
      rcases lt_or_ge z v with l|l
      · apply gone
        unfold Stage.present at *
        rwa [←Fourteen.throughout reg.right event r.1 l]
      exact e.2 z ⟨l,r.2⟩ on
    exact event.1.not_ge (Finset.min'_le _ _ (fin.mem_toFinset.mpr hit))
  have near : |x-x| < (j.M.B:ℤ) := by
    simp only [sub_self,abs_zero]
    exact_mod_cast (limits j.s).2.1
  refine ⟨v,wv,e.1.1,⟨x,b,near,stamp,event,pre,e.2 v ⟨le_rfl,e.1.1⟩⟩,rfl,?_⟩
  exact fun z l => by_contradiction (fun off => e.2 z l ((p.present _ _).mpr off))

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

