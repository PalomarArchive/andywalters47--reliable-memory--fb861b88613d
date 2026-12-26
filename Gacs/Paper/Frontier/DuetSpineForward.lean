module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineGoal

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
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

theorem inside (cnt : i ≤ 75) (act : belonging j.A o (site j y D i) t) :
    ¬endCell D (atCell j.A ⟨site j y D i,t⟩).toHead := by
  obtain ⟨k,pos,on,e⟩ := R.tests.geometry
  have q := matchPitch (c:=atCell j.A ⟨site j y D i,t⟩) pos act.1 (i*sign D) rfl
  have l := (R.tests.geometry.inner (by omega : i ≤ 120) act).1
  unfold endCell Twelve.index
  change innerAddr j.s (atCell j.A ⟨site j y D i,t⟩).addr.val at l
  rw [Int.emod_eq_of_lt l.1 l.2,q]
  cases D <;> simp [sign,Twelve.endAddr,innerAddr,Twelve.center] at on e ⊢ <;> omega

theorem forward (cnt : i ≤ 75) (start : beginRim j.s a ≤ t) (done : t ≤ b)
    (act : belonging j.A o (site j y D i) t)
    (contact : j.contact (site j y D i) D t) :
    belonging j.A o (site j y D (i+1)) t := by
  let r := ray j.s y D
  have bond : siblings (atCell j.A ⟨r.place i,t⟩) (atCell j.A ⟨r.place (i+1),t⟩) D := by
    rw [←R.tests.back]; exact contact
  have hot := (geared j.s a).trans_le start
  have late := (warmRim j.s a).1.trans hot
  have real (n : ℕ) (l : n ≤ 120) (live : (atCell j.A ⟨r.place n,t⟩).kind.live) :
      Twelve.legal (atCell j.A ⟨r.place n,t⟩).toHead :=
    (R.tests.columns n l).legal (j.table (Sprout.funds j))
      (by rw [(R.tests.columns n l).high]; exact late) live
      (R.tests.see n l _ ⟨le_self_add.trans late.le,done⟩)
  have adj := real _ (by omega) bond.1
  have peer := real _ (by omega) bond.2.1
  have edge := R.inside cnt act
  have eq := (same_colony bond).mpr edge
  have pos : r.place (i+1) = neighborSite j.s (r.place i) D := by
    have x := R.tests.back (i:=i)
    rw [Gap15.near,(R.tests.columns 0 (by decide)).width] at x
    refine x.symm.trans ?_
    cases D <;> simp [Ten.shift,neighborSite,sign,sub_eq_add_neg,r]
  have aligned : Twelve.colony (r.place (i+1)) (atCell j.A ⟨r.place (i+1),t⟩).toHead = o := by
    refine Eq.trans ?_ (((Twelve.placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony (r.place i) _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right
    (R.tests.older _ (by omega) t ⟨hot.le,done⟩ aligned)
  exact ⟨((Twelve.placed _ _ peer).1 good).symm.trans aligned,good⟩

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

