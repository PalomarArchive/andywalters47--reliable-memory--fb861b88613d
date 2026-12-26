module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainCredit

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

def staysOn (j : MachineStage g) (o x : ℤ) (u v : Time) :=
  ∀ z ∈ Set.Icc u v, belonging j.A o x z

def installedAfter (j : MachineStage g) (o x : ℤ) (D : Bool) (a u v : Time) :=
  ∃ p q, u < q ∧ Taken j.A x (startRim j.s a) v o p q D

/-- Certificate for the last edge on a level-count interval.
Earlier changes can be ignored whenever there is a later installation. -/
def record (j : MachineStage g) (o : ℤ) (i : ℕ) (a u v : Time) :=
  let x := siteAt (g:=g) j o i
  let y := siteAt (g:=g) j o (i+1)
  (locked (g:=g) j o i a u ∧ staysOn (g:=g) j o x u v ∧ staysOn (g:=g) j o y u v) ∨
  installedAfter (g:=g) j o x true a u v ∨ installedAfter (g:=g) j o y false a u v

structure Log (j : MachineStage g) (o : ℤ) (a u v : Time) : Prop where
  earned : score (g:=g) j o a u ≤ score (g:=g) j o a v
  same : score (g:=g) j o a v = score (g:=g) j o a u →
    ∀ i < 128, locked (g:=g) j o i a v → record (g:=g) j o i a u v

theorem Change.log (C : Change (g:=g) j o a b u v) : Log (g:=g) j o a u v := by
  refine ⟨C.onChange.1,?_⟩
  intro e i ok after
  by_cases old : locked (g:=g) j o i a u
  · exact .inl ⟨old,C.steady.hold (pair old).1 (pair after).1,
      C.steady.hold (pair old).2 (pair after).2⟩
  have gain := Finset.mem_sdiff.mpr
    ⟨memLink.mpr ⟨ok,after⟩,fun h => old (memLink.mp h).2⟩
  obtain ⟨k,⟨_,_,_,p,h⟩|⟨_,_,_,p,h⟩⟩ := C.onChange.2 e i gain
  · exact .inr (.inl ⟨p,v,C.next,h⟩)
  exact .inr (.inr ⟨p,v,C.next,h⟩)

theorem installedAfter.longer (h : installedAfter (g:=g) j o x D a u v)
    (vt : v ≤ t) (stay : staysOn (g:=g) j o x v t) :
    installedAfter (g:=g) j o x D a u t := by
  obtain ⟨p,q,uq,e⟩ := h
  exact ⟨p,q,uq,⟨e.first,e.read,e.latest.trans vt,e.early,e.change,e.grant,
    glue e.kept stay⟩⟩

theorem installedAfter.since (h : installedAfter (g:=g) j o x D a v t) (uv : u ≤ v) :
    installedAfter (g:=g) j o x D a u t := by
  obtain ⟨p,q,vq,e⟩ := h
  exact ⟨p,q,uv.trans_lt vq,e⟩

theorem installedAfter.absence (h : installedAfter (g:=g) j o x D a u v)
    (hold : staysOn (g:=g) j o x u v) : False := by
  obtain ⟨p,q,uq,e⟩ := h
  have old := (e.grant.issued (e.kept q ⟨le_rfl,e.latest⟩).2
    (j.protocol (Sprout.funds j)).heal).1
  have empty := e.grant.2.2.2 _ ⟨le_max_right u p,max_lt uq e.prior⟩
  have present := (hold _ ⟨le_max_left u p,(max_lt uq e.prior).le.trans e.latest⟩).2
  change (j.A.F (j.A.h x (max u p))).kind = .member at present
  rw [empty,old] at present
  cases present

theorem Log.paste (left : Log (g:=g) j o a u v) (right : Log (g:=g) j o a v t)
    (uv : u ≤ v) (vt : v ≤ t) : Log (g:=g) j o a u t := by
  refine ⟨left.earned.trans right.earned,?_⟩
  intro eq i ok after
  have first := left.earned.antisymm (right.earned.trans eq.le)
  rcases right.same (eq.trans first) i ok after with ⟨middle,l,r⟩|p|p
  · rcases left.same first.symm i ok middle with ⟨prior,L,R⟩|p|p
    · exact .inl ⟨prior,glue L l,glue R r⟩
    · exact .inr (.inl (p.longer vt l))
    exact .inr (.inr (p.longer vt r))
  · exact .inr (.inl (p.since uv))
  exact .inr (.inr (p.since uv))

theorem stayLog (j : MachineStage g) (o : ℤ) (a u : Time) : Log (g:=g) j o a u u := by
  refine ⟨le_rfl,?_⟩
  intro _ i _ h
  exact .inl ⟨h,by intro z k;rw [k.1.antisymm k.2 |>.symm];exact (pair h).1,
    by intro z k;rw [k.1.antisymm k.2 |>.symm];exact (pair h).2⟩

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

