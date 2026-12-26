module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainSplit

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

def same (j : MachineStage g) (u v : Time) :=
  ∀ x z, u ≤ z → z < v → j.h x z = j.h x u

theorem homeEq (e : j.h x u = j.h x v) :
    belonging j.A o x u ↔ belonging j.A o x v := by
  simp only [belonging,Fifteen.baseAt,atCell]
  change Twelve.origin x (j.A.F (j.h x u)).toCell.toHead = o ∧
    (j.A.F (j.h x u)).toCell.kind = .member ↔ _
  rw [e]
  exact Iff.rfl

theorem same.hold (eq : same (g:=g) j u v)
    (home : belonging j.A o x u) (atV : belonging j.A o x v) :
    ∀ z ∈ Set.Icc u v, belonging j.A o x z := by
  intro z range
  rcases range.2.lt_or_eq with h|rfl
  · exact (homeEq (eq _ _ range.1 h)).mpr home
  exact atV

theorem same.protect (eq : same (g:=g) j u v)
    (L : Lane (g:=g) j o x a b) (R : ∀ D, Lane (g:=g) j o (near j.A x D) a b)
    (early : a+j.s.high ≤ u) (uv : u < v) (done : v ≤ b)
    (both : ∀ D, firm (g:=g) j o x D a u) : belonging j.A o x v := by
  have old := (both true).here
  by_contra loss
  obtain ⟨z,uz,zv,sw,off,_⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=x) (P:=fun m => m = j.h x u) uv.le rfl
    (fun h => loss ((homeEq h).mpr old))
  have ze := zv.eq_or_lt.resolve_right (fun h => off (eq x z uz.le h))
  subst z
  exact loss (noSplit L R early uv done both
    (fun _ h => (homeEq (eq _ _ h.1 h.2)).mpr old)
    (fun D _ h => (homeEq (eq _ _ h.1 h.2)).mpr (both D).flip.here) sw)

/-- Every new interior occupation comes attached to a single
existing member. No simultaneous change can lose the issuer. -/
theorem same.arrived (eq : same (g:=g) j u v)
    (L : Lane (g:=g) j o x a b)
    (start : beginRim j.s a ≤ u) (uv : u < v) (done : v ≤ b)
    (before : ¬belonging j.A o x u) (here : belonging j.A o x v) :
    ∃ D p, Taken j.A x (startRim j.s a) v o p v D ∧
      belonging j.A o (near j.A x D) u ∧ grantEdge (g:=g) j o x D a v := by
  rcases L.story (start.trans uv.le) done here with prior|⟨p,q,D,gift⟩
  · exact (before (prior u ⟨start,uv.le⟩)).elim
  have uq := lt_of_not_ge (fun h => before (gift.kept _ ⟨h,uv.le⟩))
  have qv := gift.latest.eq_or_lt.resolve_right fun h =>
    before ((homeEq (eq _ _ uq.le h)).mp (gift.kept _ ⟨le_rfl,gift.latest⟩))
  subst q
  have f := Sprout.funds j
  have restore : Restored j.A x D p v v :=
    ⟨gift.prior,gift.early,gift.change,gift.grant,gift.latest,fun z h => (gift.kept z h).2⟩
  have keep := (restore.parent j.ground (j.protocol f)
    L.covered (le_self_add.trans_lt (gift.first.trans gift.prior)) done).1
  have donor := gift.parent (j.table f) (L.scan done)
  have run (z) (h : z ∈ Set.Icc p v) :=
    stillHere (keep.during le_rfl h.1 h.2) donor
  refine ⟨D,p,gift,?_,p,v,gift,run⟩
  rcases le_total p u with k|k
  · exact run _ ⟨k,uv.le⟩
  exact (homeEq (eq _ _ k gift.prior)).mp donor

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

