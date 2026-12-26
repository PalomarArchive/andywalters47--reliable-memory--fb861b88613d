module

public import Mine.LipChain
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

/-! §17.2. Two neighbours cannot pass each other. Fix a member x and measure its neighbour y by the signed
height difference D = potential k y - potential k x. If x is about to move by k and D ≥ 1, no call of y
takes D below 1 while x stands still. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.LipCount
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen Control
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k r : Bool} {a c : ℤ}

/-- A member that stays a member keeps its address. -/
theorem addr_call (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (reg : regularMember (cells i).center) :
    z.repair.addr = (cells i).center.addr := by
  rcases step.switch (by rw [here]; trivial) (by rw [now]; trivial) with h|h
  · exact h.2.symm
  have e := h.2
  unfold finishPiece at e
  split_ifs at e with bad g
  · exact absurd (congrArg Prod.fst e) (by
      change Kind.latent ≠ z.repair.kind
      intro q
      exact Kind.noConfusion (q.trans now))
  all_goals
    have w : asAddress (cells i).center = z.repair.addr := congrArg (fun q => q.2.1) e
    rw [←w]
    apply Subtype.ext
    change (cells i).center.addr.val % (s.Q:ℤ) = _
    exact Int.emod_eq_of_lt reg.2.1 reg.2.2

theorem pot_shift {x y : Cell s} (n : ℤ) (h : y.addr = x.addr) :
    potential k y (a+n) = potential k x a + 2*signed k n := by
  cases k <;> simp only [potential,signed,height,centerDist,h,Bool.false_eq_true,ite_false,ite_true] <;> ring

/-- What the pull of a member says about any neighbour it read. -/
theorem pull_sees (go : Seventeen.moves (pulseRead i) i.center.2.depth) (r : Bool) :
    i.adjacent r = true ∧ Matched (cells i).center ((cells i).side r) r ∧
      1 ≤ jump i.center.2.raise (cells i).center ((cells i).side r) ∧
      (jump i.center.2.raise (cells i).center ((cells i).side r) ≤ 1 →
        ((cells i).side r).frozen.val ≠ 0 ∧ (i.side r).2.raise = i.center.2.raise) := by
  obtain ⟨v,h⟩ := id go
  have pos : 0 < jump i.center.2.raise (cells i).center ((cells i).side r) := by
    have e : r = v ∨ r = !v := by cases r <;> cases v <;> decide
    rcases e with rfl|rfl
    · exact h.2.2.2.2.2.2.1
    have := h.2.2.2.2.2.1
    change jump i.center.2.raise (cells i).center ((cells i).side (!v)) = 1 at this
    omega
  refine ⟨(h.2.2.2.1 r).1,(h.2.2.2.1 r).2,pos,fun small => ?_⟩
  exact (checks go r (by
    change |jump i.center.2.raise (cells i).center ((cells i).side r)| ≤ 1
    rw [abs_le]; omega)).1

/-- The state of y after n calls: not past x, and if it touches x then marked or far from its own step. -/
structure Safe (k : Bool) (base : ℤ) (n : ℕ) (y : Control.D s) (c D : ℤ) : Prop where
  lift : representsOn y.repair.toCell c
  gap : potential k y.repair.toCell c = base+D
  above : 1 ≤ D
  slow : k = false → D = 1 → y.repair.frozen.val ≠ 0 ∨ 65 ≤ y.marchWait.val+n

theorem Safe.step {base D : ℤ} {n : ℕ} (h : Safe k base n i.center.2 c D) (step : Control.Follows i z)
    (here : i.center.2.kind = .member) (now : z.kind = .member) (reg : regularMember (cells i).center)
    (odd : D % 2 = 1) (few : n ≤ 60)
    (calm : D = 1 → (cells i).center.frozen.val ≠ 0 → i.center.2.raise = !k →
      ¬Seventeen.moves (pulseRead i) i.center.2.depth) :
    ∃ c' D', Safe k base (n+1) z c' D' ∧ D' % 2 = 1 ∧ |D'-D| ≤ 2 := by
  have addr := addr_call step here now reg
  have shift (m : ℤ) : potential k z.repair.toCell (c+m) = base+(D+2*signed k m) := by
    rw [pot_shift (x:=(cells i).center) m addr]
    have := h.gap
    change potential k (cells i).center c = _ at this
    rw [this]; ring
  have above := h.above
  cases turned step here now with
  | stay q =>
    refine ⟨c+0,D,⟨q c h.lift,by rw [shift]; cases k <;> simp [signed],above,?_⟩,odd,by simp⟩
    intro low one
    by_contra! no
    obtain ⟨bare,count,_⟩ := low_call step here now (by omega)
    rcases h.slow low one with m|m
    · exact m bare
    omega
  | rise q bare due full =>
    refine ⟨c+1,D+2*signed k 1,⟨q c h.lift,shift 1,?_,fun _ _ => .inr (by omega)⟩,by omega,?_⟩
    · cases k
      · simp only [signed,Bool.false_eq_true,ite_false]
        have : D ≠ 1 := by
          intro one
          rcases h.slow rfl one with m|m
          · exact m bare
          omega
        omega
      simp only [signed,ite_true]; omega
    cases k <;> simp [signed]
  | pull q mark paid go full =>
    refine ⟨c+sign i.center.2.raise,D+2*signed k (sign i.center.2.raise),
      ⟨q c h.lift,shift _,?_,fun _ _ => .inr (by omega)⟩,by omega,?_⟩
    · by_cases same : i.center.2.raise = k
      · rw [same]
        cases k <;> simp [signed,sign] <;> omega
      have flip : i.center.2.raise = !k := by
        generalize i.center.2.raise = q at same ⊢
        cases q <;> cases k <;> simp_all
      have : D ≠ 1 := fun one => calm one mark flip go
      rw [flip]
      cases k <;> simp [signed,sign] <;> omega
    generalize i.center.2.raise = q
    cases q <;> cases k <;> simp [signed,sign]

/-- A pull against a touching neighbour finds that neighbour marked with the same sign. -/
theorem touching {x : Cell s} (r : Bool) (go : Seventeen.moves (pulseRead i) i.center.2.depth)
    (e : ((cells i).side r).age = x.age) (f : ((cells i).side r).addr = x.addr)
    (hx : representsOn x a) (hc : representsOn (cells i).center c)
    (one : potential k (cells i).center c = potential k x a + 1) (flip : i.center.2.raise = !k) :
    ((cells i).side r).frozen.val ≠ 0 ∧ (i.side r).2.raise = !k := by
  obtain ⟨_,m,_,small⟩ := pull_sees go r
  have hx' : representsOn ((cells i).side r) a := by unfold representsOn at *; rwa [e]
  have same : potential k ((cells i).side r) a = potential k x a := by
    unfold potential height centerDist; rw [f]
  have cd := neighbours m
  have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
  rw [←same] at one
  have near : |2*(a-c)| ≤ 2 := by
    unfold potential height at one
    cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at one <;>
      rw [abs_le] <;> constructor <;> omega
  rw [abs_le] at near
  have j := jump_liftOn (k:=i.center.2.raise) hc hx' (by omega) (by omega)
  have val : jump i.center.2.raise (cells i).center ((cells i).side r) = 1 := by
    rw [j,flip]
    unfold potential at one ⊢
    cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false]
      at one ⊢ <;> omega
  have := small (by omega)
  rwa [flip] at this
end
end Gacs.Paper.Frontier.Stage.LipCount
#print axioms Gacs.Paper.Frontier.Stage.LipCount.Safe.step
#print axioms Gacs.Paper.Frontier.Stage.LipCount.touching
