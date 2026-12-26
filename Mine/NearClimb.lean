module

public import Finish.RowOn
public import Mine.NearSideEnd
public import Mine.LipCall

/-! One call of an unmarked member that is lowest among its linked neighbours: the inner one is a tick ahead and a linked
outer one is at the same tick. The countdown then runs on every call, also at the last tick, and at its end the age
steps up. An unmarked member never steps down. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {x y : Cell s} {c : Bool}

/-- Calls left before the step. An empty countdown is loaded by one more call. -/
def cost (w : Counter p₁) : ℕ := if w.val = 0 then 133 else w.val

theorem cost_le (w : Counter p₁) : cost w ≤ 133 := by
  have h := w.isLt
  have e : p₁ = 132 := rfl
  unfold cost
  split_ifs <;> omega

theorem cost_drop (w : Counter p₁) (ne : w.val ≠ 1) : cost (waitStep true w).2 < cost w := by
  have h := w.isLt
  have e : p₁ = 132 := rfl
  unfold cost
  by_cases zero : w.val = 0
  · have : (waitStep true w).2 = loaded p₁ := by simp [waitStep,zero]
    rw [this,ite_eq_left zero]
    have top : (loaded p₁).val = 132 := rfl
    rw [top]
    decide
  have : (waitStep true w).2.val = w.val-1 := by simp [waitStep,zero,ne]
  rw [this,ite_eq_right zero,ite_eq_right (by omega)]
  omega

/-- Two members at neighbouring addresses and ages in one layer stay linked when the first steps. -/
theorem plus_link (h : siblings x y c) (mx : x.kind = .member) (my : y.kind = .member)
    (next : y.addr.val = x.addr.val+sign c) (ages : common (plus x) y) : siblings (plus x) y c := by
  have kx : (plus x).kind = .member := mx
  have px : (plus x).addr = x.addr := rfl
  refine ⟨by rw [kx]; decide,by rw [my]; decide,.inl ⟨ages,by rw [px]; exact next,?_,?_,?_⟩,h.2.2.2.1,?_⟩
  · rw [kx,my]
  · simp [growthLink,kx,my]
  · simp [growthLink,kx,my]
  intro g
  rw [kx] at g; cases g

/-- The same for a member and any live neighbour of its own work period, such as an arm. -/
theorem plus_arm (h : siblings x y c) (w : sameWork x y c) (mx : x.kind = .member)
    (ages : common (plus x) y) : siblings (plus x) y c := by
  have kx : (plus x).kind = .member := mx
  refine ⟨by rw [kx]; decide,h.2.1,.inl ⟨ages,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2⟩,h.2.2.2.1,?_⟩
  intro g
  rw [kx] at g; cases g

/-- Linked cells of the same age are in the same work period. -/
theorem same_work (h : siblings x y c) (e : y.age.val = x.age.val) : sameWork x y c := by
  rcases h.2.2.1 with w|w
  · exact w
  have size := (stages s).1
  have wide : 4*s.Q ≤ s.U := le_add_self
  rcases w.crossing with ⟨_,a,b⟩|⟨_,a,b⟩ <;> omega

/-- An unmarked member keeps its age or steps up by one; from the last tick it steps to 0. -/
theorem keeps (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0) :
    z.repair.age.val = (cells i).center.age.val ∨ z.repair.age.val = (cells i).center.age.val+1 ∨
      ((cells i).center.age.val = s.U-1 ∧ z.repair.age.val = 0) := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have head := step.head live.1
  rcases (step.survivor old live).2 with ⟨_,e⟩|⟨f,_,e⟩
  · rw [e] at head
    have age : z.repair.age = ageOut i := congrArg Head.age head
    rw [ageOut,ite_eq_right (fun h => h.2 cold),movement,marchStep_eq] at age
    change _ = (march (cells i) i.center.2.marchWait).1.age at age
    unfold march at age
    split_ifs at age with go
    · right; left
      rw [age]
      exact (plus_age go.2.2.1).1
    left
    rw [age]
  right; right
  rw [e] at head
  have age : z.repair.age = zeroAge s := congrArg Head.age head
  exact ⟨f.1,by rw [age]; rfl⟩

/-- The extra price of a doomed cell: one call clears the mark, and that call may reset the countdown. -/
def fee : Bool → ℕ
  | true => 133
  | false => 0

theorem fee_false : fee false = 0 := rfl
theorem fee_true : fee true = 133 := rfl

theorem fee_le (b : Bool) : fee b ≤ 133 := by
  cases b
  · exact le_of_eq_of_le fee_false (Nat.zero_le _)
  exact le_of_eq fee_true

theorem cost_pos (w : Counter p₁) : 1 ≤ cost w := by
  unfold cost
  split_ifs <;> omega

/-- One call of an unmarked member in the last ticks that is lowest among its linked neighbours, under the joint rule.
Either the age steps, or it stays and the countdown plus the fee for a doomed cell drops. -/
theorem climb_permit (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (late : s.U-3*s.Q < (cells i).center.age.val)
    (adj : i.adjacent c = true)
    (pair : Matched (cells i).center ((cells i).side c) c)
    (inner : ((cells i).side c).kind = .member ∧
      ((cells i).side c).addr.val = (cells i).center.addr.val+sign c ∧
      Thirteen.ahead ((cells i).side c) (cells i).center ∧
      ((((cells i).side c).age.val = (cells i).center.age.val+1 ∧ (cells i).center.age.val < s.U-1) ∨
        ((cells i).center.age.val = s.U-1 ∧ ((cells i).side c).age.val = 0)))
    (outer : i.adjacent (!c) = true → siblings (cells i).center ((cells i).side (!c)) (!c) →
      (Thirteen.ahead (cells i).center ((cells i).side (!c)) ∧
        ((cells i).side (!c)).age.val = (cells i).center.age.val) ∨
      ((cells i).center.age.val = s.U-1 ∧ acceptsCut (cells i).center ((cells i).side (!c))) ∨
      EndPermit (cells i).center ((cells i).side (!c)) (!c)) :
    (z.repair.age.val = (cells i).center.age.val ∧
        cost z.marchWait+fee z.repair.doomed < cost i.center.2.marchWait+fee (cells i).center.doomed) ∨
      z.repair.age.val = (cells i).center.age.val+1 ∨
      ((cells i).center.age.val = s.U-1 ∧ z.repair.age.val = 0) := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have mem : (cells i).center.kind = .member := here
  have head := step.head live.1
  have clock := LipCount.march_form step here now
  have size := (stages s).1
  have order := (stages s).2
  have span : s.U = s.stop+4*s.Q := rfl
  rcases (step.survivor old live).2 with ⟨no,e⟩|⟨f,_,e⟩
  swap
  · right; right
    rw [e] at head
    have age : z.repair.age = zeroAge s := congrArg Head.age head
    exact ⟨f.1,by rw [age]; rfl⟩
  rw [e] at head
  have age : z.repair.age = ageOut i := congrArg Head.age head
  have fate : z.repair.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i :=
    congrArg Head.doomed head
  have plain : ¬Control.decision i := fun h => by
    have a := h.1
    omega
  rw [ite_eq_right plain] at fate
  have keep : z.repair.doomed = true → (cells i).center.doomed = true := fun on =>
    (end_retained i late).symm.trans (headDoom_true i (fate.symm.trans on))
  have fall : fee z.repair.doomed ≤ fee (cells i).center.doomed := by
    cases hz : z.repair.doomed
    · exact le_of_eq_of_le fee_false (Nat.zero_le _)
    exact le_of_eq (congrArg fee (keep hz).symm)
  rw [ite_eq_right no,march_member i here] at clock
  rw [ageOut,ite_eq_right (fun h => h.2 cold),movement,marchStep_eq] at age
  change _ = (march (cells i) i.center.2.marchWait).1.age at age
  by_cases last : (cells i).center.age.val = s.U-1
  · have stay := Thirteen.stationary (cells i) i.center.2.marchWait (.inr last)
    rw [stay] at age
    have zero : ((cells i).side c).age.val = 0 := by
      rcases inner.2.2.2 with h|h
      · omega
      exact h.2
    by_cases doom : (cells i).center.doomed = true
    · have off : ¬doomPhase s (cells i).center.age.val := fun bad => by
        have := bad.2.2
        omega
      have clear : headDoom i = false := by
        unfold headDoom
        rw [ite_eq_right off,ite_eq_left (show i.center.2.kind = .member ∧
          ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i) from ⟨here,.inr (.inl ⟨last,c,adj,pair,zero⟩)⟩)]
      have hi := cost_le z.marchWait
      have lo := cost_pos i.center.2.marchWait
      left
      refine ⟨by rw [age],?_⟩
      rw [fate,clear,doom,fee_false,fee_true]
      omega
    have clean : (cells i).center.doomed = false := Bool.eq_false_iff.mpr doom
    have safe : safeCut i := by
      intro _ _ r adj' memberAt link
      rcases show r = c ∨ r = (!c) by cases r <;> cases c <;> decide with rfl|rfl
      · exact .inl ⟨inner.2.2.1,zero⟩
      rcases outer adj' link with ⟨far,same⟩|⟨_,ok⟩|permit
      · exact .inr ⟨far,by omega⟩
      · exact ok
      exact (permit.2.2.1 memberAt).elim
    have quiet : ¬pressure i := fun h => h.1 here
    have chan : ¬channel i.center.2.kind := by
      rw [here]
      rintro ⟨r,h⟩
      cases h
    have paid : paidCut i := ⟨last,here,clean,cold,safe⟩
    have more : i.center.2.marchWait.val ≠ 1 := fun one =>
      no ⟨last,quiet,chan,.inl cold,safe,fun _ _ => one,
        fun _ g => (Bool.false_ne_true (clean.symm.trans g)).elim⟩
    rw [ite_eq_left paid] at clock
    have gone : z.repair.doomed = false :=
      fate.trans (headDoom_false i ((end_retained i late).trans clean))
    left
    refine ⟨by rw [age],?_⟩
    rw [gone,clean,clock]
    exact Nat.add_lt_add_right (cost_drop _ more) _
  have young : (cells i).center.age.val < s.U-1 := by
    have := (cells i).center.age.isLt
    omega
  have up := (plus_age (x:=(cells i).center) young).1
  have free : mayMarch (cells i) := by
    refine ⟨cold,young,fun r adj' link => ?_⟩
    rcases show r = c ∨ r = (!c) by cases r <;> cases c <;> decide with rfl|rfl
    · left
      refine plus_link link mem inner.1 inner.2.1 (.inr ⟨inner.2.2.1,?_⟩)
      rcases inner.2.2.2 with h|h
      · unfold Thirteen.layer
        rw [up]
        omega
      omega
    rcases outer adj' link with ⟨far,same⟩|later
    swap
    · exact later.elim (fun bad => (last bad.1).elim) Or.inr
    left
    refine plus_arm link (same_work link same) mem (.inl ⟨far,?_⟩)
    unfold Thirteen.layer
    rw [up]
    omega
  have np : ¬paidCut i := fun h => last h.1
  have form : (shoulderMarch (cells i) i.center.2.marchWait).2 = (waitStep true i.center.2.marchWait).2 := by
    simp only [shoulderMarch,resumed,free,not_true_eq_false,and_false,ite_false,march]
  rw [ite_eq_right np,movement,marchStep_eq,form] at clock
  unfold march at age
  by_cases one : i.center.2.marchWait.val = 1
  · right; left
    rw [ite_eq_left ⟨(fires _).mpr one,free⟩] at age
    rw [age]
    exact up
  left
  rw [ite_eq_right (fun h => one ((fires _).mp h.1))] at age
  refine ⟨by rw [age],?_⟩
  rw [clock]
  exact Nat.add_lt_add_of_lt_of_le (cost_drop _ one) fall


/-- The previous prospective climb also follows with its original inputs. -/
theorem climb_doom (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (late : s.U-3*s.Q < (cells i).center.age.val)
    (adj : i.adjacent c = true)
    (pair : Matched (cells i).center ((cells i).side c) c)
    (inner : ((cells i).side c).kind = .member ∧
      ((cells i).side c).addr.val = (cells i).center.addr.val+sign c ∧
      Thirteen.ahead ((cells i).side c) (cells i).center ∧
      ((((cells i).side c).age.val = (cells i).center.age.val+1 ∧ (cells i).center.age.val < s.U-1) ∨
        ((cells i).center.age.val = s.U-1 ∧ ((cells i).side c).age.val = 0)))
    (outer : i.adjacent (!c) = true → siblings (cells i).center ((cells i).side (!c)) (!c) →
      (Thirteen.ahead (cells i).center ((cells i).side (!c)) ∧
        ((cells i).side (!c)).age.val = (cells i).center.age.val) ∨
      ((cells i).center.age.val = s.U-1 ∧ acceptsCut (cells i).center ((cells i).side (!c)))) :
    (z.repair.age.val = (cells i).center.age.val ∧
        cost z.marchWait+fee z.repair.doomed < cost i.center.2.marchWait+fee (cells i).center.doomed) ∨
      z.repair.age.val = (cells i).center.age.val+1 ∨
      ((cells i).center.age.val = s.U-1 ∧ z.repair.age.val = 0) :=
  climb_permit step here now cold late adj pair inner fun side link =>
    (outer side link).imp_right Or.inl

/-- The same call read with the clock of a window that has not been moved. -/
theorem climb_permit_on [z₀ : Gacs.Paper.Frontier.Shift] (still : z₀.back = 0)
    (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (late : s.U-3*s.Q < (cells i).center.age.on)
    (adj : i.adjacent c = true)
    (pair : Matched (cells i).center ((cells i).side c) c)
    (inner : ((cells i).side c).kind = .member ∧
      ((cells i).side c).addr.val = (cells i).center.addr.val+sign c ∧
      Thirteen.ahead ((cells i).side c) (cells i).center ∧
      ((((cells i).side c).age.on = (cells i).center.age.on+1 ∧ (cells i).center.age.on < s.U-1) ∨
        ((cells i).center.age.on = s.U-1 ∧ ((cells i).side c).age.on = 0)))
    (outer : i.adjacent (!c) = true → siblings (cells i).center ((cells i).side (!c)) (!c) →
      (Thirteen.ahead (cells i).center ((cells i).side (!c)) ∧
        ((cells i).side (!c)).age.on = (cells i).center.age.on) ∨
      ((cells i).center.age.on = s.U-1 ∧ acceptsCut (cells i).center ((cells i).side (!c))) ∨
      EndPermit (cells i).center ((cells i).side (!c)) (!c)) :
    (z.repair.age.on = (cells i).center.age.on ∧
        cost z.marchWait+fee z.repair.doomed < cost i.center.2.marchWait+fee (cells i).center.doomed) ∨
      z.repair.age.on = (cells i).center.age.on+1 ∨
      ((cells i).center.age.on = s.U-1 ∧ z.repair.age.on = 0) := by
  obtain ⟨n⟩ := z₀
  change n = 0 at still
  subst still
  exact climb_permit step here now cold late adj pair inner outer

/-- The same call read with the clock of a window that has not been moved. -/
theorem climb_doom_on [z₀ : Gacs.Paper.Frontier.Shift] (still : z₀.back = 0)
    (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (late : s.U-3*s.Q < (cells i).center.age.on)
    (adj : i.adjacent c = true)
    (pair : Matched (cells i).center ((cells i).side c) c)
    (inner : ((cells i).side c).kind = .member ∧
      ((cells i).side c).addr.val = (cells i).center.addr.val+sign c ∧
      Thirteen.ahead ((cells i).side c) (cells i).center ∧
      ((((cells i).side c).age.on = (cells i).center.age.on+1 ∧ (cells i).center.age.on < s.U-1) ∨
        ((cells i).center.age.on = s.U-1 ∧ ((cells i).side c).age.on = 0)))
    (outer : i.adjacent (!c) = true → siblings (cells i).center ((cells i).side (!c)) (!c) →
      (Thirteen.ahead (cells i).center ((cells i).side (!c)) ∧
        ((cells i).side (!c)).age.on = (cells i).center.age.on) ∨
      ((cells i).center.age.on = s.U-1 ∧ acceptsCut (cells i).center ((cells i).side (!c)))) :
    (z.repair.age.on = (cells i).center.age.on ∧
        cost z.marchWait+fee z.repair.doomed < cost i.center.2.marchWait+fee (cells i).center.doomed) ∨
      z.repair.age.on = (cells i).center.age.on+1 ∨
      ((cells i).center.age.on = s.U-1 ∧ z.repair.age.on = 0) := by
  obtain ⟨n⟩ := z₀
  change n = 0 at still
  subst still
  exact climb_doom step here now cold late adj pair inner outer

theorem keeps_on [z₀ : Gacs.Paper.Frontier.Shift] (still : z₀.back = 0)
    (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0) :
    z.repair.age.on = (cells i).center.age.on ∨ z.repair.age.on = (cells i).center.age.on+1 ∨
      ((cells i).center.age.on = s.U-1 ∧ z.repair.age.on = 0) := by
  obtain ⟨n⟩ := z₀
  change n = 0 at still
  subst still
  exact keeps step here now cold
end
end Gacs.Paper.Frontier.Stage.NearTurn
