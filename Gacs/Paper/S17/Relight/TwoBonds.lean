module

public import Gacs.Paper.S17.Relight.ShoulderEntry
public import Gacs.Paper.Gap15.ActualGlue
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

/-! §17.2 → §20.2. When a live late pair includes an actual new
member, avoid any requirement that the gap was empty 51,190 dwells
after the damage. Derive locking on the pair and on every already
established bond from the true local clocks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {η : ℝ} {j : Stage p η} {x y : ℤ} {k i : ℕ}
  {a b u t v : Time} {dir : Bool}

namespace Chain

/-- The two possible orders of birth. At least one of the present
members has a real switch with the preceding two-dwell blackout. The
older member may already have been live at the injury. -/
def laterGrant (j : Stage p η) (x y : ℤ) (u t : Time) :=
  ∃ a b, a ≤ b ∧ b ≤ u ∧
    MemberRun j.A x a t ∧ MemberRun j.A y b t ∧
    (a+2*j.s.high ≤ b ∨ j.FreshRun x a) ∧ j.FreshRun y b

def contactOrder (j : Stage p η) (x : ℤ) (k : ℕ) (u t : Time) :=
  let l := Nineteen.place j.s x k
  let r := Nineteen.place j.s x (k+1)
  laterGrant j l r u t ∨ laterGrant j r l u t

theorem laterGrant.awake (f : funded j.s) (g : laterGrant j x y u t)
    (pos : near j.A x dir = y) (old : u ≤ a) (left : a ≤ b) (last : b ≤ t)
    (h : siblings (j.occupant x a) (j.occupant y a) dir) :
    siblings (j.occupant x b) (j.occupant y b) dir := by
  subst y
  obtain ⟨l,r,lr,ru,leftRun,rightRun,warm,fresh⟩ := g
  exact fresh_lock f (leftRun.until (lr.trans (ru.trans (old.trans left))) last)
    (rightRun.until (ru.trans (old.trans left)) last) lr warm fresh
    ⟨ru.trans old,left⟩ h

theorem contactOrder.lock (f : funded j.s) (g : contactOrder j x k u t)
    (old : u ≤ a) (left : a ≤ b) (last : b ≤ t)
    (h : joint j.A x a k) : joint j.A x b k := by
  rcases g with l|r
  · exact l.awake f (j.pitch_next x k).1 old left last h
  have m := r.awake f (j.pitch_next x k).2 old left last (Thirteen.swap _ _ true h)
  exact Thirteen.swap _ _ false m

/-- A resident bond only needs two prior dwells of contact,
including when the other opening is not yet closed. -/
theorem keeps_open_pair (f : funded j.s)
    (l : MemberRun j.A (Nineteen.place j.s x k) u t)
    (r : MemberRun j.A (Nineteen.place j.s x (k+1)) u t)
    (established : ∀ w ∈ Set.Icc u t, w < u+2*j.s.high → joint j.A x w k)
    (date : a ∈ Set.Icc u t) : joint j.A x a k := by
  let R := fun c : Config ℤ j.L.S =>
    siblings (j.A.F (c (Nineteen.place j.s x k))).toCell
      (j.A.F (c (Nineteen.place j.s x (k+1)))).toCell true
  refine row_induction (g:=j.h) (grid p.qread j.w j.n) R ?_ date
  intro w h prev
  rcases lt_or_ge w (u+2*j.s.high) with before|after
  · exact established _ h before
  have y := j.glue_at (r:=true) f (l.until h.1 h.2)
    (by rw [(j.pitch_next x k).1];exact r.until h.1 h.2) after
    (fun z h => by rw [(j.pitch_next x k).1];exact prev z h)
  rw [(j.pitch_next x k).1] at y
  exact y

end Chain
end
end Gacs.Paper.Frontier.Stage
