module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageGift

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

/-- The physical neighbor offset also holds at both boundary addresses. -/
theorem offsetPitch (j : MachineStage g) (x : ℤ) (D : Bool) :
    near j.A x D = x+sign D*j.s.B := by
  change Ten.shift x D j.s.B = _
  cases D <;> simp [sign,Ten.shift,sub_eq_add_neg]

theorem homePeer (R : Lane (g:=g) j o (near j.A x D) a b)
    (atT : t ∈ Set.Icc a b) (act : belonging j.A o x t)
    (edge : ¬endCell D (atCell j.A ⟨x,t⟩).toHead) (hit : j.contact x D t) :
    belonging j.A o (near j.A x D) t := by
  have bond : siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨near j.A x D,t⟩) D := hit
  have adj : Twelve.legal (atCell j.A ⟨x,t⟩).toHead := (j.data x t).core.property
  have peer : Twelve.legal (atCell j.A ⟨near j.A x D,t⟩).toHead := (j.data _ _).core.property
  have eq := (same_colony bond).mpr edge
  have pos : near j.A x D = neighborSite j.s x D := offsetPitch j x D
  have aligned : Twelve.colony (near j.A x D) (atCell j.A ⟨near j.A x D,t⟩).toHead = o := by
    refine Eq.trans ?_ (((Twelve.placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony x _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right (R.older _ atT aligned)
  exact ⟨((Twelve.placed _ _ peer).1 good).symm.trans aligned,good⟩

def aimed (s : Level) (o x : ℤ) (D : Bool) (n : ℕ) :=
  ∃ k : ℤ, x = o+k*s.B ∧ innerAddr s k ∧
    (if D then k+n ≤ Twelve.center s else Twelve.center s+n ≤ k)

theorem aimed.notEnd (way : aimed j.s o x D n) (act : belonging j.A o x t) :
    ¬endCell D (atCell j.A ⟨x,t⟩).toHead := by
  obtain ⟨k,pos,on,side⟩ := way
  have q : (atCell j.A ⟨x,t⟩).addr.val = k := by
    simpa using matchPitch (c:=atCell j.A ⟨x,t⟩) pos act.1 0 (by simp)
  unfold endCell Twelve.index
  rw [q,Int.emod_eq_of_lt on.1 on.2]
  change k ≠ Twelve.endAddr j.s D
  have := reach_modulus j.s
  cases D <;> simp [Twelve.endAddr,innerAddr,Twelve.center] at on side ⊢ <;> omega

/-- A grant to a pitch at least twenty-one to one side of the
center cannot have come from further out. -/
theorem direction (L : Lane (g:=g) j o x a b)
    (way : aimed j.s o x D n) (far : 21 ≤ n) (tb : t ≤ b)
    (e : Taken j.A x (startRim j.s a) t o u w dir) : dir = D := by
  have parent := e.parent (j.table (Sprout.funds j)) (L.scan tb)
  have z := (e.grant.issued (e.kept w ⟨le_rfl,e.latest⟩).2 (j.protocol (Sprout.funds j)).heal).2.2.1
  have give := z.2.2.1
  change directionOK dir (j.fields.repair _).toActor.toCell at give
  rw [j.fields.actor] at give
  obtain ⟨k,pos,_,side⟩ := way
  have q := matchPitch (c:=atCell j.A ⟨near j.A x dir,u⟩) pos parent.1 _ (offsetPitch j x dir)
  change directionOK (s:=j.s) dir (atCell j.A ⟨near j.A x dir,u⟩) at give
  unfold directionOK towards at give
  rw [q] at give
  cases D <;> cases dir <;> simp [sign,Twelve.delta,abs_le] at give side ⊢ <;> omega

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

