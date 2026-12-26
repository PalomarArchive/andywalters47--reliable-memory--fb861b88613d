module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainSingle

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

/-- The same receipt provides both the grant and the uninterrupted
issuer dates through the actual arrival, even if the sample preceded u. -/
theorem donorLife (L : Lane (g:=g) j o x a b)
    (end' : v ≤ b) (gift : Taken j.A x (startRim j.s a) v o p q D) :
    staysOn (g:=g) j o (near j.A x D) p q := by
  have f := Sprout.funds j
  have restore : Restored j.A x D p q v :=
    ⟨gift.prior,gift.early,gift.change,gift.grant,gift.latest,fun z h => (gift.kept z h).2⟩
  have keep := (restore.parent j.ground (j.protocol f)
    L.covered (le_self_add.trans_lt (gift.first.trans gift.prior)) (gift.latest.trans end')).1
  have donor := gift.parent (j.table f) (L.scan end')
  intro z h
  exact stillHere (keep.during le_rfl h.1 h.2) donor

theorem birthEnd (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u)
    (level : flat (g:=g) j o a b u v)
    (ok : i ≤ 128) (uq : u < q)
    (gift : Taken j.A (siteAt (g:=g) j o i) (startRim j.s a) v o p q (!D)) :
    (0 < i ∧ i < 128) ∧ ¬firm (g:=g) j o (siteAt (g:=g) j o i) D a q := by
  let x := siteAt (g:=g) j o i
  have vb := (level v ⟨uq.le.trans gift.latest,le_rfl⟩).2
  have behind : firm (g:=g) j o x (!D) a q :=
    .inr (.inl ⟨p,q,⟨gift.first,gift.read,le_rfl,gift.early,gift.change,gift.grant,
      fun z h => gift.kept z ⟨h.1,h.2.trans gift.latest⟩⟩,donorLife (P.lane _ ok) vb gift⟩)
  obtain ⟨n,rfl⟩ := switches_integer j.gridline gift.change
  have pos : 0 < n := by exact_mod_cast (zero_le.trans_lt uq)
  let k := n-1
  have kn : k+1 = n := by unfold k;omega
  let z := max (max u p) (k:Time)
  have uz : u ≤ z := le_max_of_le_left (le_max_left _ _)
  have pz : p ≤ z := le_max_of_le_left (le_max_right _ _)
  have zq : z < n := max_lt (max_lt uq gift.prior) (by exact_mod_cast (by omega : k < n))
  have C : Change (g:=g) j o a b z n := by
    refine ⟨P,start.trans uz,zq,gift.latest.trans vb,?_⟩
    intro y t zt tn
    have mark (w : Time) (zw : z ≤ w) (wn : w < n) : ⌊w⌋₊ = k := by
      have low : k ≤ ⌊w⌋₊ := (Nat.le_floor_iff zero_le).mpr ((le_max_right _ _).trans zw)
      have hi : ⌊w⌋₊ < n := (Nat.floor_lt zero_le).mpr wn
      omega
    exact (j.gridline y t).trans ((congrArg (fun m : ℕ => j.h y (m:Time))
      ((mark t zt tn).trans (mark z le_rfl zq).symm)).trans (j.gridline y z).symm)
  have absent : ¬onRow (g:=g) j o i z := by
    have old := (gift.grant.issued (gift.kept _ ⟨le_rfl,gift.latest⟩).2
      (j.protocol (Sprout.funds j)).heal).1
    intro h
    have present := h.2
    change (j.A.F (j.A.h x z)).kind = .member at present
    rw [gift.grant.2.2.2 _ ⟨pz,zq⟩,old] at present
    cases present
  have atZ := P.ends z ⟨C.start,zq.le.trans C.finish⟩ i
  have lo := Nat.pos_of_ne_zero fun h => absent (atZ (.inl h))
  have hi := ok.lt_of_ne fun h => absent (atZ (.inr h))
  refine ⟨⟨lo,hi⟩,fun front => ?_⟩
  have eq := (level _ ⟨uq.le,gift.latest⟩).1.trans
    (level z ⟨uz,zq.le.trans gift.latest⟩).1.symm
  cases i with
  | zero => omega
  | succ i =>
    cases D
    · exact C.single eq (by omega) absent (reverse.mp front) behind
    exact C.single eq (by omega) absent (reverse.mp behind) front


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

