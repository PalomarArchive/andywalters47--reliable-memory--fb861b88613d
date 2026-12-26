module

public import Gacs.Paper.S17.OnDuty

/-! 17.2 → Waiting.openSide. While the next position stays empty of members its donor is continuously exposed, provided the actual donor is not at its last age. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace Rims
variable (r : Rims s)

/-- The current donor lies in the colony on every scheduled turn. -/
theorem on_grid (k : i < r.length) : r.addr i < s.Q := by
  cases i
  · exact r.donor.1
  rename_i n
  exact (r.motion (Nat.lt_of_succ_lt k)).2.1.trans_le r.inside

/-- From the scheduled donor the forward neighbor is the next target. -/
theorem aimed (A : Scene s S D) (o : ℤ) (k : i < r.length) :
    near A (r.point A o i) r.rightward = r.point A o (i+1) := by
  have e : near A (r.point A o (i+1)) (!r.rightward) = r.point A o i :=
    r.neighbor A o k
  rw [←e]
  have h := Gap15.back_site A (r.point A o (i+1)) (!r.rightward)
  rw [Bool.not_not] at h
  exact h

end Rims

/-- A paired edge of the portal is exactly a paired edge of the actual
adjacent letters. A masked or off-grid neighbor cannot supply this test. -/
theorem portal_pair {portal : Portal s A.M}
    (actor : ∀ z, (portal.repair z).toActor = A.F z)
    (h : paired (repairCells (localView portal A.h x b)) j) :
    Gap15.neighborsAt A x j b := by
  let i := Ten.neighborhood A.M.L A.M.B (atTime A.h b) x
  have adj : (view A.M.L A.F A.M.B (atTime A.h b) x).adjacent j := h.1
  have eq := (location A.M.L A.F adj).2.2
  have pair := h.2
  change siblings (portal.repair (A.h x b)).toActor.toCell
    (portal.repair ((ports A.M.L i).side j)).toActor.toCell j at pair
  rw [actor,actor] at pair
  change A.F ((ports A.M.L i).side j) = _ at eq
  rw [eq] at pair
  exact pair

namespace RepairInterval
variable (r : RepairInterval A (rimSpace A o) a t)
    (stay : Retained A o a d) (dt : d ≤ t)
    (turn : i < rim.length)
    (ready : workingAt A o rim a i)
    (time : rounds A a (i+1) ≤ d)
include r stay dt turn ready time

/-- A member who has been seen by the beginning of a turn stays
through the complete final reserve of that turn on the retained branch. -/
theorem current : MemberRun A (rim.point A o i) (rounds A a i) (rounds A a (i+1)) := by
  have step := earlier A a (Nat.le_succ i)
  obtain ⟨v,av,vr,w⟩ := ready
  exact (r.runs stay dt ⟨rim.addr i,rim.on_grid turn,rfl⟩ av (vr.trans (step.trans time)) w).during vr step time

/-- No bid is hidden by a false younger contact when this donor
is away from its last age, even if the target is a live nonmember. -/
theorem open_face (p : Protocol f) (gone : missingAt A o rim a i)
    (age : ∀ x ∈ rimSpace A o, ∀ v ∈ Set.Icc a t, member A x v →
      (A.F (A.h x v)).age.val ≠ s.U-1)
    (l : rounds A a i ≤ b) (k : b ≤ rounds A a (i+1)) :
    ¬Gap15.neighborsAt A (rim.point A o i) rim.rightward b := by
  intro h
  have alive := (r.current stay dt turn ready time).live b ⟨l,k⟩
  have iq := rim.on_grid turn
  have ab : a ≤ b := le_self_add.trans l
  have bd := k.trans time
  have law := rim.can_aim turn (atCell A ⟨rim.point A o i,b⟩)
    (stay.aligned _ iq b ab bd alive) alive
  have support := h
  unfold Gap15.neighborsAt at support
  have neighbor : near A (rim.point A o (i+1)) (!rim.rightward) = rim.point A o i :=
    rim.neighbor A o turn
  rw [rim.aimed A o turn] at support
  have site : rim.point A o (i+1) ∈ rimSpace A o :=
    ⟨rim.addr (i+1),(rim.motion turn).2.1.trans_le rim.inside,rfl⟩
  have result := at_contact (j:= !rim.rightward) (r.tests _ site) r.ground p.table
    ab (bd.trans dt) (r.youngAt _ site)
  rw [neighbor,Bool.not_not] at result
  rcases result alive (fun w => law.2 (.inl ⟨alive,w⟩)) support with m|cut
  · exact gone b l k m
  exact age _ ⟨_,iq,rfl⟩ b ⟨ab,bd.trans dt⟩ alive cut.2

end RepairInterval

end
end Gacs.Paper.Seventeen
