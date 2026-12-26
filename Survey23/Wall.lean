module

public import Survey23.Descend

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
namespace Interior

/-- The grant chain cannot traverse forty-four levels. Each
step uses the child's actual lifetime and current load. -/
theorem exhausted (ramp : Ramp (g:=g) j o a b u v i D)
    (left : n+1 ≤ i) (right : i+n+1 ≤ 500)
    (paid : u+length j.s n ≤ v)
    (cost : ∀ z ∈ Set.Icc u v, 43 < n+loadAt j.fields ⟨siteAt (g:=g) j o i,z⟩) :
    False := by
  induction n generalizing i u v with
  | zero =>
    have high := cost v ⟨le_self_add.trans paid,le_rfl⟩
    have low : loadAt j.fields ⟨siteAt (g:=g) j o i,v⟩ ≤ 43 := load_bound _ _
    omega
  | succ n ih =>
    obtain ⟨q,c,uq,space,cv,child,rise⟩ := ramp.descend left right paid
    refine ih child (by unfold nextTo; split <;> omega) (by unfold nextTo; split <;> omega) space ?_
    intro z h
    have before := cost z ⟨uq.le.trans h.1,h.2.trans cv⟩
    have after := rise z h
    omega

theorem wallStep : WallStep := by
  intro g j o a b u v i D P start space level left right life
  let t := u+145000000*j.s.high
  have tv : t ≤ v := space
  by_contra absent
  have r : Ramp (g:=g) j o a b u t i D :=
    ⟨P,start,fun z k => level z ⟨k.1,k.2.trans tv⟩,le_rfl,by omega,by split <;> omega,
      fun z k => life z ⟨k.1,k.2.trans tv⟩,absent⟩
  apply exhausted (n:=44) r (by omega) (by omega)
  · unfold t length
    rw [←mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro z h
  omega


end Interior
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
