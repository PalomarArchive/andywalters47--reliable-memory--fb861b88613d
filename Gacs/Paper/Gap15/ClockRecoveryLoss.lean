module

public import Gacs.Paper.Gap15.ClockRecoveryDate
public import Gacs.Paper.S17.TipTrace
public import Gacs.Paper.S17.ScarPrice
public import Gacs.Paper.S17.ScarArea
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! G · §17.2 → §20.2. An unstruck interrupted column has an actual outgoing call followed by an actual new installation. Price its spatial influence from the time of the first loss, through the last held read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot

def directHit (i : ℕ) :=
  ∃ y t, hitAt j.s j.L j.h e.y e.a false y t ∧
    y ∈ Ten.I j.s.B (Nineteen.place j.s e.y i) true

/-- The loss has to be followed by a real return and the first
failed call must be inside the recovery interval. -/
def vacancy (b a : Time) (i : ℕ) :=
  let x := Nineteen.place j.s e.y i
  ∃ c ∈ Set.Ioo b a, ¬member j.A x c ∧
    (∀ u ∈ Set.Ico b c, member j.A x u) ∧
    (∃ r, PhysicalRead j.A x r c ∧ member j.A x r) ∧
    (∃ v ≤ a, Entrance j.A x c v) ∧
    ∀ n : ℕ, n ≤ 500000000 → c ≤ b+(n:Time)*(j.M.P.lower/4) →
      ∃ m, tipIn j.s i n m ∧ e.directHit m

namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
    (d : e.Record e.v w v) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w)
include q d room debt cost

theorem clean (on : i < j.s.Q) (clear : ¬e.directHit i) :
    ∀ u ∈ Set.Icc (seedAt j.s w) t, guard j.M j.h (Nineteen.place j.s e.y i) u true :=
  fun _ h => (d.window room debt cost).outside_scar on
    ((seed_date cost).ge.trans (add_le_add_left h.1 _)) (h.2.trans q.high.1) clear

theorem exit (f : funded j.s) (young : j.belowAtOn e.y (j.s.Q/2) b)
    (on : i < j.s.Q) (clear : ¬e.directHit i) (date : u ∈ Set.Icc b a)
    (lost : ¬member j.A (Nineteen.place j.s e.y i) u) : e.vacancy b a i := by
  let y := Nineteen.place j.s e.y i
  have big := room_of_width j.s room
  have fresh := d.settled_before cost
  have old := (q.before f big cost fresh on ⟨(q.order cost).1,le_rfl⟩).1
  obtain ⟨c,bc,cu,sw,dead,pre⟩ := firstExit (x:=y) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite date.1 old lost
  have ca := cu.trans date.2
  have live : member j.A y a :=
    (((e.body f q.high.2.1).rows a ⟨le_rfl,(q.order cost).2⟩).2.2 _ on).2
  obtain ⟨v,va,incoming⟩ := member_entry (j:=j) (x:=y) ca dead live
  have travel := q.clean d room debt cost on clear c
    ⟨(q.order cost).1.trans bc.le,ca.trans (q.order cost).2⟩
  have left := outgoing (j:=j) (x:=y) bc travel sw (fun _ h => pre _ h.1 h.2)
  refine ⟨c,⟨bc,incoming.later.trans_le va⟩,dead,fun _ h => pre _ h.1 h.2,
    left,⟨v,va,incoming⟩,?_⟩
  intro n cap span
  obtain ⟨m,loc,z,when',hit⟩ := q.influence f big fresh young cost on
    ⟨bc.le,ca⟩ dead n cap span
  refine ⟨m,loc,?_⟩
  by_contra off
  exact hit (q.clean d room debt cost loc.1 off z
    ⟨when'.1,when'.2.trans (ca.trans (q.order cost).2)⟩)

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
