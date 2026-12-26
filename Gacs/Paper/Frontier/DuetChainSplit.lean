module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainPending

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

/-- An inner site with two counted edges survives the next change.
The two neighbors are needed only on the half-open interval. They
are allowed to switch, and even to leave, at the very same time. -/
theorem noSplit (L : Lane (g:=g) j o x a b)
    (neighbors : ∀ D, Lane (g:=g) j o (near j.A x D) a b)
    (early : a+j.s.high ≤ v) (vt : v < t) (done : t ≤ b)
    (edgesAt : ∀ D, firm (g:=g) j o x D a v)
    (held : ∀ z ∈ Set.Ico v t, belonging j.A o x z)
    (each : ∀ D, ∀ z ∈ Set.Ico v t, belonging j.A o (near j.A x D) z)
    (change : switch j.h x t) : belonging j.A o x t := by
  have av := le_self_add.trans early
  suffices atT : Seventeen.member j.A x t by
    have run : MemberRun j.A x v t := by
      apply L.run av vt.le done
      intro z h
      rcases h.2.lt_or_eq with before|rfl
      · exact (held _ ⟨h.1,before⟩).2
      exact atT
    exact stillHere run (held _ ⟨le_rfl,vt⟩)
  by_contra gone
  have test := L.covered.check (.inl rfl) (av.trans vt.le) done
  obtain ⟨u,read,m⟩ := outgoing (j:=j) vt test change (fun _ h => (held _ h).2)
  have au : a ≤ u := le_of_add_le_add_right (early.trans (vt.trans read.short).le)
  have present : belonging j.A o x u := by
    rcases le_total v u with h|h
    · exact held u ⟨h,read.before⟩
    have old := held v ⟨le_rfl,vt⟩
    simp only [belonging,Fifteen.baseAt,atCell] at old ⊢
    rw [read.held v h vt] at old
    exact old
  have low := L.young u ⟨au,read.before.le.trans done⟩ present
  obtain ⟨price,unbraced⟩ := low read gone
  have pair (D : Bool) : joining (g:=g) j o x D u := by
    rcases lt_or_ge u v with h|h
    · exact (edgesAt D).pending L (neighbors D) (vt.le.trans done) vt read price h
    have new := (edgesAt D).extend L (neighbors D) h (read.before.le.trans done)
      (fun _ e => held _ ⟨e.1,e.2.trans_lt read.before⟩)
      (fun _ e => each D _ ⟨e.1,e.2.trans_lt read.before⟩)
    exact ⟨new.flip.here,new.contact L (neighbors D) (read.before.le.trans done)⟩
  have ok := L.covered.check (.inl rfl) au (read.before.le.trans done)
  exact unbraced (secure ok (pair true).2 (pair true).1.2 (pair false).2 (pair false).1.2)

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

