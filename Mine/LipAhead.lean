module

public import Mine.LipCross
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

/-! §17.2. One call against a linked neighbour, at any age, and the one-sided comparison used on both rays. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.LipCount
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen Control
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k r : Bool} {a c C : ℤ}

/-- After its call a member is within one of a linked neighbour it read. No age is excluded. -/
theorem close_call (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (adj : i.adjacent r = true)
    (m : Matched (cells i).center ((cells i).side r) r)
    (link : siblings (cells i).center ((cells i).side r) r) :
    Close z.repair.toCell ((cells i).side r) := by
  by_cases young : (cells i).center.age.val < s.U-1
  · exact close_step step here now young adj m link
  have lt := (cells i).center.age.isLt
  have last : (cells i).center.age.val = s.U-1 := by omega
  have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have head := step.head live.1
  have base := close_of_link m link
  have addr := addr_call step here now m.this
  rcases (step.survivor old live).2 with ⟨no,e⟩|⟨f,q,e⟩
  · rw [e] at head
    have age : z.repair.age = ageOut i := congrArg Head.age head
    by_cases cold : (cells i).center.frozen.val = 0
    · rw [ageOut,ite_eq_right (fun h => h.2 cold),movement,marchStep_eq] at age
      change _ = (march (cells i) i.center.2.marchWait).1.age at age
      unfold march at age
      rw [ite_eq_right (fun h => by have := h.2.2.1; omega)] at age
      exact base.same age addr
    rw [ageOut,ite_eq_left ⟨here,cold⟩,rephase] at age
    split_ifs at age with go paid
    · obtain ⟨b,g,d⟩ := base (cells i).center.age.on (lift_self _)
      have cd := neighbours m
      have small : |jump i.center.2.raise (cells i).center ((cells i).side r)| ≤ 1 := by
        unfold height at d
        rw [abs_le] at d
        rw [jump_liftOn (lift_self _) g (by omega) (by omega)]
        unfold potential height
        cases i.center.2.raise <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;>
          rw [abs_le] <;> constructor <;> linarith [d.1,d.2]
      have one := (checks go r small).2
      change jump i.center.2.raise (cells i).center ((cells i).side r) = 1 at one
      have p := lift_self (cells i).center
      refine close_of_lifts (advancesOn (y:=z.repair.toCell) p age) (offset_lift (y:=(cells i).side r) p) ?_
      have cd : centerDist z.repair.toCell = centerDist (cells i).center := by unfold centerDist; rw [addr]
      unfold height
      rw [cd]
      generalize i.center.2.raise = k at one ⊢
      cases k <;> simp only [jump,signed,Bool.false_eq_true,ite_false,ite_true,sign] at one ⊢ <;>
        rw [abs_le] <;> constructor <;> linarith
    · exact base.same age addr
    exact base.same age addr
  rw [e] at head
  have doom : (cells i).center.doomed = false := by
    by_contra h
    exact q (.inl (by simpa using h))
  have age : z.repair.age.val = 0 := congrArg Fin.val (congrArg Head.age head)
  have wrap : ((s.U-1:ℕ):ZMod s.U)+1 = 0 := by
    have : ((s.U-1+1:ℕ):ZMod s.U) = 0 := by rw [show s.U-1+1 = s.U by omega,ZMod.natCast_self]
    push_cast at this
    exact this
  have p := lift_self (cells i).center
  have start (y : Cell s) (zero : y.age.val = 0) : representsOn y ((cells i).center.age.on+1) := by
    unfold representsOn
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,on_mod,on_mod,zero,last,Nat.zero_add,ZMod.natCast_mod,
      ZMod.natCast_mod,Nat.cast_add,add_right_comm,wrap,zero_add]
  have up := start z.repair.toCell age
  have cd : centerDist z.repair.toCell = centerDist (cells i).center := by unfold centerDist; rw [addr]
  have nb := neighbours m
  rcases f.2.2.2.2.1 here doom r adj m.that.1 link with ⟨g,y⟩|⟨g,y⟩
  · refine close_of_lifts up (start _ y) ?_
    unfold height; rw [cd,abs_le]; omega
  have same : ((cells i).side r).age = (cells i).center.age := Fin.ext (y.trans last.symm)
  refine close_of_lifts up (b:=(cells i).center.age.on) (by unfold representsOn; rw [same]; exact p) ?_
  unfold height; rw [cd,abs_le]
  unfold Thirteen.ahead at g
  omega

/-- In the direction k, y is at most one behind x and at most C in front, in some lift. -/
def Ahead (k : Bool) (C : ℤ) (x y : Cell s) := ∀ a, representsOn x a →
  ∃ c, representsOn y c ∧ potential k x a-1 ≤ potential k y c ∧ potential k y c ≤ potential k x a+C

variable {x y w : Cell s}

theorem Close.ahead (h : Close x y) (k : Bool) (hC : 1 ≤ C) : Ahead k C x y := by
  intro a ha
  obtain ⟨c,hc,d⟩ := h a ha
  rw [abs_le] at d
  refine ⟨c,hc,?_,?_⟩ <;> cases k <;>
    simp only [potential,signed,Bool.false_eq_true,ite_false,ite_true] <;> linarith [d.1,d.2]

theorem Ahead.symm (h : Ahead k C x y) : Ahead (!k) C y x := by
  intro c hc
  obtain ⟨b,hb,lo,hi⟩ := h x.age.on (lift_self _)
  obtain ⟨m,e⟩ := lifts_differ hb hc
  refine ⟨x.age.on+m*s.U,(lift_self x).shift m,?_⟩
  rw [e]
  cases k <;> simp only [potential,signed,height,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,
    Bool.not_false] at lo hi ⊢ <;> constructor <;> linarith

theorem Ahead.mono (h : Ahead k C x y) (l : C ≤ c) : Ahead k c x y := fun a ha => by
  obtain ⟨b,hb,lo,hi⟩ := h a ha
  exact ⟨b,hb,lo,by linarith⟩

theorem odd_gap (m : Matched x y r) (a b : ℤ) : (potential k y b-potential k x a) % 2 = 1 := by
  have := neighbours m
  cases k <;> simp only [potential,signed,height,Bool.false_eq_true,ite_false,ite_true] <;> omega
end
end Gacs.Paper.Frontier.Stage.LipCount
#print axioms Gacs.Paper.Frontier.Stage.LipCount.close_call
