module

public import Mine.LipRoad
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

/-! §17.2. Two linked cells of any live kinds, the first at an interior place. Their places are neighbours,
two members are matched, and a member is linked to a non-member only across the turn: the member has age 0
and the other the last age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {x y : Cell s} {r : Bool}

theorem member_place (l : Twelve.legal x.toHead) (m : x.kind = .member) :
    0 ≤ x.addr.val ∧ x.addr.val < s.Q ∧ place x = x.addr.val := by
  have h : innerAddr s x.addr.val := by simpa [Twelve.legal,m] using l
  exact ⟨h.1,h.2,Int.emod_eq_of_lt h.1 h.2⟩

theorem member_regular (l : Twelve.legal x.toHead) (m : x.kind = .member) : regularMember x :=
  ⟨m,(member_place l m).1,(member_place l m).2.1⟩

theorem place_bounds (x : Cell s) : 0 ≤ place x ∧ place x < s.Q := (located 0 x.toHead).1

/-- A live cell that is neither a member nor a germ lies outside the colony. -/
theorem extension_outer (l : Twelve.legal x.toHead) (live : x.kind.live) (m : x.kind ≠ .member)
    (g : x.kind ≠ .germ) : x.addr.val < 0 ∨ (s.Q:ℤ) ≤ x.addr.val := by
  unfold Twelve.legal at l
  cases k : x.kind with
  | vac => exact (live.1 k).elim
  | latent => exact (live.2 k).elim
  | germ => exact (g k).elim
  | member => exact (m k).elim
  | channel j =>
    rw [k] at l
    cases j <;> simp only [arm,Bool.false_eq_true,ite_false,ite_true] at l <;> omega
  | growth j =>
    rw [k] at l
    cases j <;> simp only [arm,Bool.false_eq_true,ite_false,ite_true] at l <;> omega

theorem link_place (h : siblings x y r) (lo : 0 < place x) (hi : place x < s.Q-1) :
    place y = place x + sign r := by
  rcases h.2.2.1 with w|w
  · refine (Twelve.boundary r x.toHead y.toHead w.2.1).mpr ?_
    unfold endCell endAddr
    change ¬place x = _
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact w.address

/-- A member linked to a non-member at the neighbouring place. -/
theorem mixed_ages (lx : Twelve.legal x.toHead) (ly : Twelve.legal y.toHead) (h : siblings x y r)
    (step : place y = place x + sign r) (m : x.kind = .member) (n : y.kind ≠ .member) :
    x.age.val = 0 ∧ y.age.val = s.U-1 := by
  obtain ⟨x0,xQ,px⟩ := member_place lx m
  obtain ⟨y0,yQ⟩ := place_bounds y
  rcases h.2.2.1 with w|w
  · have g : y.kind ≠ .germ := fun g => by
      have := w.2.2.1.mpr g
      rw [m] at this; cases this
    have out := extension_outer ly h.2.1 n g
    have := w.2.1
    omega
  rcases w.crossing with ⟨_,c⟩|⟨near,c⟩
  · exact c
  exfalso
  have g : y.kind ≠ .germ := fun g => w.second ⟨g,m,c⟩
  have out := extension_outer ly h.2.1 n g
  unfold Thirteen.ahead centerDist center at near
  rcases abs_cases (x.addr.val-(s.Q:ℤ)/2) with ⟨e,_⟩|⟨e,_⟩ <;>
    rcases abs_cases (y.addr.val-(s.Q:ℤ)/2) with ⟨f,_⟩|⟨f,_⟩ <;> rw [e,f] at near <;> omega

theorem link_static (lx : Twelve.legal x.toHead) (ly : Twelve.legal y.toHead) (h : siblings x y r)
    (inside : ¬endCell r x.toHead) :
    place y = place x + sign r ∧
    (x.kind = .member → y.kind = .member → Matched x y r) ∧
    (x.kind = .member → y.kind ≠ .member → x.age.val = 0 ∧ y.age.val = s.U-1) ∧
    (x.kind ≠ .member → y.kind = .member → y.age.val = 0 ∧ x.age.val = s.U-1) ∧
    ∀ a, representsOn x a → ∃ b, representsOn y b ∧ |a-b| ≤ 1 := by
  have step : place y = place x + sign r := (Thirteen.same_colony h).mpr inside
  refine ⟨step,fun m n => ?_,mixed_ages lx ly h step,fun m n => ?_,fun a ha => ?_⟩
  · refine ⟨member_regular lx m,member_regular ly n,?_,(link_facts _ _ _ h).2.1⟩
    rw [←(member_place lx m).2.2,←(member_place ly n).2.2]; exact step
  · exact mixed_ages ly lx (swap _ _ _ h) (by rw [reverse_sign]; omega) n m
  refine ⟨_,offset_lift ha,?_⟩
  rw [show a-(a+Fourteen.offset x.age y.age) = -Fourteen.offset x.age y.age by ring,abs_neg]
  exact Fifteen.sibling_offset h
end
end Gacs.Paper.Frontier.Stage
