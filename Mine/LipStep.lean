module

public import Finish.Axis
public import Mine.LipCount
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

/-! Lemma 17.2(4), one call at a time. A member that reads a linked neighbour ends the call within one
height of what it read, whether it stepped, was pulled or stayed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {x y z : Cell s} {r : Bool} {a b : ℤ}

theorem lift_self (x : Cell s) : representsOn x x.age.on := by simp [representsOn]

/-- Every lift of the first clock has a lift of the second within one height. -/
def Close (x y : Cell s) := ∀ a, representsOn x a → ∃ b, representsOn y b ∧ |height x a-height y b| ≤ 1

theorem representsOn.shift (h : representsOn x a) (m : ℤ) : representsOn x (a+m*s.U) := by
  unfold representsOn at *
  push_cast
  rw [h]
  simp

theorem lifts_differ (h : representsOn x a) (g : representsOn x b) : ∃ m : ℤ, b = a+m*s.U := by
  unfold representsOn at h g
  have e : ((b-a:ℤ):ZMod s.U) = 0 := by rw [Int.cast_sub,h,g,sub_self]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact ⟨m,by rw [mul_comm]; omega⟩

theorem close_of_lifts (h : representsOn x a) (g : representsOn y b) (d : |height x a-height y b| ≤ 1) :
    Close x y := by
  intro c hc
  obtain ⟨m,rfl⟩ := lifts_differ h hc
  refine ⟨_,g.shift m,?_⟩
  unfold height at *
  rwa [show 2*(a+m*(s.U:ℤ))+centerDist x-(2*(b+m*(s.U:ℤ))+centerDist y) =
    2*a+centerDist x-(2*b+centerDist y) by ring]

theorem Close.symm (h : Close x y) : Close y x := by
  obtain ⟨b,g,d⟩ := h x.age.on (lift_self x)
  exact close_of_lifts g (lift_self x) (by rwa [abs_sub_comm])

/-- The lift of the neighbour named by the stored age difference. -/
theorem offset_lift (h : representsOn x a) : representsOn y (a+offset x.age y.age) := by
  have e : ((Fourteen.offset x.age y.age : ℤ) : ZMod s.U) = (y.age.val : ZMod s.U)-(x.age.val : ZMod s.U) := by
    unfold Fourteen.offset Eight.amod
    simp
  unfold representsOn at *
  rw [Int.cast_add,h,e,Gacs.Paper.Frontier.on_mod,Gacs.Paper.Frontier.on_mod,ZMod.natCast_mod,ZMod.natCast_mod,
    Nat.cast_add,Nat.cast_add]
  ring

theorem close_of_jump (k : Bool) (d : |jump k x y| ≤ 1) : Close x y := by
  refine close_of_lifts (lift_self x) (offset_lift (lift_self x)) ?_
  unfold height
  cases k <;> simp only [jump,signed,Bool.false_eq_true,ite_false,ite_true] at d <;>
    rw [abs_le] at * <;> constructor <;> linarith [d.1,d.2]

theorem close_of_link (m : Matched x y r) (h : siblings x y r) : Close x y := by
  have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
  have near : |offset x.age y.age| ≤ 1 := by
    rcases (link_facts _ _ _ h).1 with g|⟨u,z,w⟩|⟨u,z,w⟩
    · exact (Fifteen.common_offset g).2
    · have := (Fifteen.cut_offset w z).2
      rw [abs_le]; omega
    have := (Fifteen.cut_offset w z).1
    rw [abs_le]; omega
  rw [abs_le] at near
  have e := joined_heightOn m (lift_self x) (offset_lift (lift_self x))
    (by omega) (by omega) h
  exact close_of_lifts (lift_self x) (offset_lift (lift_self x))
    (by rw [abs_le]; omega)

/-- Heights only see the age and the address. -/
theorem Close.same (h : Close x y) (age : z.age = x.age) (addr : z.addr = x.addr) : Close z y := by
  intro a ha
  have : representsOn x a := by unfold representsOn at *; rwa [←age]
  obtain ⟨b,g,d⟩ := h a this
  exact ⟨b,g,by simpa only [height,centerDist,addr] using d⟩

open Control in
theorem close_step {i : Ten.Input (S s)} {z : D s} (step : Follows i z)
    (here : i.center.2.kind = .member) (now : z.kind = .member)
    (young : (cells i).center.age.val < s.U-1) (adj : i.adjacent r = true)
    (m : Matched (cells i).center ((cells i).side r) r)
    (link : siblings (cells i).center ((cells i).side r) r) :
    Close z.repair.toCell ((cells i).side r) := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have head := step.head live.1
  have base := close_of_link m link
  rcases (step.survivor old live).2 with ⟨_,e⟩|⟨f,_,_⟩
  swap
  · have e : (cells i).center.age.val = s.U-1 := f.1
    omega
  rw [e] at head
  have age : z.repair.age = ageOut i := congrArg Head.age head
  have addr : z.repair.addr = (cells i).center.addr := by
    rcases step.switch old live with h|h
    · exact h.2.symm
    have e : (cells i).center.age.val = s.U-1 := h.1
    omega
  by_cases cold : (cells i).center.frozen.val = 0
  · rw [ageOut,ite_eq_right (fun h => h.2 cold),movement,marchStep_eq] at age
    change _ = (march (cells i) i.center.2.marchWait).1.age at age
    unfold march at age
    split_ifs at age with go
    · have link' := (go.2.2.2 r adj link).resolve_right fun permit => permit.2.2.1 m.that.1
      have m' : Matched (plus (cells i).center) ((cells i).side r) r := ⟨m.this,m.that,m.next,m.fit⟩
      exact (close_of_link m' link').same age addr
    exact base.same age addr
  rw [ageOut,ite_eq_left ⟨here,cold⟩,rephase] at age
  split_ifs at age with go paid
  · have d : |jump i.center.2.raise (cells i).center ((cells i).side r)| ≤ 1 := by
      obtain ⟨b,g,d⟩ := base (cells i).center.age.on (lift_self _)
      have cd := neighbours m
      have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
      unfold height at d
      rw [abs_le] at d
      rw [jump_liftOn (lift_self _) g (by omega) (by omega)]
      unfold potential height
      cases i.center.2.raise <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;>
        rw [abs_le] <;> constructor <;> linarith [d.1,d.2]
    have one := (checks go r d).2
    change jump i.center.2.raise (cells i).center ((cells i).side r) = 1 at one
    have p : representsOn (cells i).center (cells i).center.age.on := by simp [representsOn]
    have q := offset_lift (y:=(cells i).side r) p
    have up := advancesOn (y:=z.repair.toCell) p age
    refine close_of_lifts up q ?_
    have cd : centerDist z.repair.toCell = centerDist (cells i).center := by unfold centerDist; rw [addr]
    unfold height
    rw [cd]
    generalize i.center.2.raise = k at one ⊢
    cases k <;> simp only [jump,signed,Bool.false_eq_true,ite_false,ite_true,sign] at one ⊢ <;>
      rw [abs_le] <;> constructor <;> linarith
  · exact base.same age addr
  exact base.same age addr
end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.close_step
