module

public import Gacs.Paper.Gap15.ClockBurnTime
public import Gacs.Paper.Gap15.ClockChild

/-! One call of a growth or channel cell outside the colony: the counter of March, the stale pin, and when the cell goes
one age up. This is the lower speed limit, per call. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The calls still owed before the next test of March, with one more while a stale pin is there. -/
def owed (z : Control.D s) : ℕ :=
  if z.repair.frozen.val = 0 then marchLeft z.marchWait
  else if z.marchWait.val = 0 then 134 else if z.marchWait.val ≤ 65 then 66 else z.marchWait.val+1

/-- No neighbour holds the centre back: each sibling link survives one more age of the centre. -/
def unheld (u : Ten.Input (Thirteen.Cell s)) : Prop :=
  ∀ j, u.adjacent j → siblings u.center (u.side j) j → siblings (plus u.center) (u.side j) j

/-- The rule for the last two calls at U-2 holds the counter. -/
def stopped (w : Ten.Input (Control.S s)) : Prop := armTurn w ∧ armHold w

theorem wait_cases (c : Counter p₁) :
    (c.val = 0 ∧ waitStep true c = (false,loaded p₁)) ∨ (c.val = 1 ∧ waitStep true c = (true,loaded p₁)) ∨
      (2 ≤ c.val ∧ (waitStep true c).1 = false ∧ (waitStep true c).2.val = c.val-1) := by
  unfold waitStep
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split_ifs with h0 h1
  · exact .inl ⟨h0,rfl⟩
  · exact .inr (.inl ⟨h1,rfl⟩)
  · exact .inr (.inr ⟨by omega,rfl,rfl⟩)

/-- The step of March by cases: it fires, or the cell stays and the counter is as listed. -/
theorem march_cases (u : Ten.Input (Thirteen.Cell s)) (c : Counter p₁) :
    (c.val = 1 ∧ mayMarch u ∧ marchStep u c = (plus u.center,loaded p₁)) ∨
      (¬(c.val = 1 ∧ mayMarch u) ∧ (marchStep u c).1 = u.center ∧
        (marchStep u c).2.val = if c.val = 0 then 132 else if c.val ≤ 65 ∧ ¬mayMarch u then 65 else c.val-1) := by
  have pz : pause = 65 := rfl
  have hw : (halfway : Counter p₁).val = 65 := rfl
  have lw : (loaded p₁ : Counter p₁).val = 132 := rfl
  have lim := c.isLt
  rcases wait_cases c with ⟨c0,e⟩|⟨c1,e⟩|⟨c2,e1,e2⟩
  · right
    refine ⟨by omega,?_,?_⟩
    · unfold marchStep
      dsimp only
      rw [e]
      simp
    · unfold marchStep
      dsimp only
      rw [e,ite_eq_right (by omega),ite_eq_left c0]
      exact lw
  · by_cases M : mayMarch u
    · left
      refine ⟨c1,M,?_⟩
      unfold marchStep
      dsimp only
      rw [e,ite_eq_left ⟨rfl,M⟩,ite_eq_right (fun h => h.2.2 M)]
    · right
      refine ⟨fun h => M h.2,?_,?_⟩
      · unfold marchStep
        dsimp only
        rw [ite_eq_right (fun h => M h.2)]
      · unfold marchStep
        dsimp only
        rw [ite_eq_left ⟨by omega,by omega,M⟩,ite_eq_right (by omega),ite_eq_left ⟨by omega,M⟩]
        exact hw
  · right
    refine ⟨by omega,?_,?_⟩
    · unfold marchStep
      dsimp only
      rw [ite_eq_right (fun h => by rw [e1] at h; exact Bool.noConfusion h.1)]
    · unfold marchStep
      dsimp only
      rw [ite_eq_right (show ¬c.val = 0 by omega)]
      by_cases b : c.val ≤ 65 ∧ ¬mayMarch u
      · rw [ite_eq_left ⟨by omega,by omega,b.2⟩,ite_eq_left b]
        exact hw
      · rw [ite_eq_right (fun h => b ⟨by omega,h.2.2⟩),ite_eq_right b]
        exact e2

variable {w : Ten.Input (Control.S s)} {d : Control.D s}

/-- An arm cell which goes on keeps its counter by the clock of March. (As `arm_count` of `March`, repeated here so that
this file needs the library only.) -/
theorem arm_clock (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member) :
    d.marchWait = marchClock w := by
  have no := (arm_motion call old live out).1
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [put_march]
  have c : (change w).kind.live := by
    have := call.kind
    rwa [this] at live
  have go : Control.continuing w (change w) := ⟨old,c⟩
  change (if Control.continuing w (change w) then if ending w then loaded p₁ else marchClock w else _) = _
  rw [ite_eq_left go,ite_eq_right no]

/-- **One call of an arm cell which goes on.** The pin is cleared. The cell keeps its age or goes one up with a full counter.
While it keeps its age, the owed calls go down to 65 and stay there, and they go down at each call which nothing holds. -/
theorem owed_step (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member)
    (ng : w.center.2.kind ≠ .germ) :
    d.repair.frozen.val = 0 ∧ owed d ≤ 132 ∧
      (d.repair.age.val = w.center.2.repair.age.val ∨ (d.repair.age.val = w.center.2.repair.age.val+1 ∧ owed d = 132)) ∧
      (d.repair.age.val = w.center.2.repair.age.val → owed d ≤ max (owed w.center.2-1) 65 ∧
        (unheld (cells w) ∨ armTurn w → ¬stopped w → w.center.2.repair.age.val < s.U-1 → owed d < owed w.center.2)) := by
  obtain ⟨_,kind,_,age⟩ := arm_motion call old live out
  have count := arm_clock call old live out
  have cold := extension_cold call old live out
  have nm : w.center.2.kind ≠ .member := fun e => out (kind.symm.trans e)
  have age' : d.repair.age.val = (movement w).1.age.val := by rw [age]
  have lw : (loaded p₁ : Counter p₁).val = 132 := rfl
  have lim := w.center.2.marchWait.isLt
  have p : p₁ = 132 := rfl
  have od : owed d = marchLeft d.marchWait := by unfold owed; rw [ite_eq_left cold]
  have frz : (cells w).center.frozen.val = w.center.2.repair.frozen.val := rfl
  have ag : (cells w).center.age.val = w.center.2.repair.age.val := rfl
  by_cases turn : armTurn w
  · have big : 1 < w.center.2.marchWait.val := turn.2.2
    have at2 : w.center.2.repair.age.val = s.U-2 := turn.2.1
    have clock : d.marchWait.val = if armHold w then w.center.2.marchWait.val else w.center.2.marchWait.val-1 := by
      rw [count,marchClock,ite_eq_right (fun q : paidCut w => nm q.2.1),ite_eq_right (fun q : preparatory w => ng q.1),ite_eq_left turn]
      split_ifs
      · rfl
      · rcases wait_cases w.center.2.marchWait with ⟨c,_⟩|⟨c,_⟩|⟨_,_,c⟩
        · omega
        · omega
        · exact c
    have same : d.repair.age.val = w.center.2.repair.age.val := by
      rw [age']
      unfold movement
      rcases march_cases (cells w) w.center.2.marchWait with ⟨c1,_⟩|⟨_,e1,_⟩
      · omega
      · rw [e1]; exact ag
    have hold3 : armHold w → w.center.2.marchWait.val ≤ 3 := fun h => by rcases h with ⟨h,_⟩|⟨h,_⟩ <;> omega
    have od' : owed d = d.marchWait.val := by
      rw [od]; unfold marchLeft
      refine ite_eq_right (fun h => ?_)
      rw [clock] at h
      split_ifs at h <;> omega
    have ow : w.center.2.marchWait.val ≤ owed w.center.2 := by
      unfold owed marchLeft
      split_ifs <;> omega
    rw [clock] at od'
    refine ⟨cold,?_,.inl same,fun _ => ⟨?_,fun _ no _ => ?_⟩⟩
    · rw [od']; split_ifs <;> omega
    · rw [od']
      split_ifs with h
      · have := hold3 h; omega
      · omega
    · rw [od',ite_eq_right (fun h => no ⟨turn,h⟩)]
      omega
  have clock : marchClock w = (movement w).2 := by
    rw [march_other w ng turn,ite_eq_right (fun q : paidCut w => nm q.2.1)]
  have cnt : d.marchWait.val = (movement w).2.val := by rw [count,clock]
  unfold movement at age' cnt
  rcases march_cases (cells w) w.center.2.marchWait with ⟨c1,M,e⟩|⟨no,e1,e2⟩
  · rw [e] at age' cnt
    have up := (plus_age M.2.1).1
    have full : owed d = 132 := by rw [od]; unfold marchLeft; rw [cnt,lw]; rfl
    refine ⟨cold,full.le,.inr ⟨by rw [age',up,ag],full⟩,fun same => ?_⟩
    rw [age',up,ag] at same
    omega
  · rw [e1] at age'
    rw [e2] at cnt
    have same : d.repair.age.val = w.center.2.repair.age.val := by rw [age',ag]
    have od' : owed d = d.marchWait.val := by
      rw [od]; unfold marchLeft
      refine ite_eq_right (fun h => ?_)
      rw [cnt] at h
      split_ifs at h with h0 h1
      exact h1 ⟨by omega,fun M => no ⟨by omega,M⟩⟩
    rw [cnt] at od'
    have ow : owed w.center.2 = if w.center.2.repair.frozen.val = 0 then marchLeft w.center.2.marchWait
      else if w.center.2.marchWait.val = 0 then 134 else if w.center.2.marchWait.val ≤ 65 then 66
      else w.center.2.marchWait.val+1 := rfl
    have ml : marchLeft w.center.2.marchWait = if w.center.2.marchWait.val = 0 then p₁+1 else w.center.2.marchWait.val := rfl
    refine ⟨cold,?_,.inl same,fun _ => ⟨?_,fun free₀ _ low => ?_⟩⟩
    · rw [od']; split_ifs <;> omega
    · rw [od',ow,ml]; split_ifs <;> omega
    · have free := free₀.resolve_right turn
      have M : mayMarch (cells w) ↔ w.center.2.repair.frozen.val = 0 :=
        ⟨fun h => frz ▸ h.1,fun h => ⟨frz.trans h,by rw [ag]; exact low,fun j x y => .inl (free j x y)⟩⟩
      rw [od',ow,ml]
      by_cases f : w.center.2.repair.frozen.val = 0
      · have M' := M.mpr f
        have c1 : w.center.2.marchWait.val ≠ 1 := fun h => no ⟨h,M'⟩
        rw [ite_eq_left f,ite_eq_right (fun h : w.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells w) => h.2 M')]
        split_ifs <;> omega
      · have M' : ¬mayMarch (cells w) := fun h => f (M.mp h)
        rw [ite_eq_right f]
        by_cases c65 : w.center.2.marchWait.val ≤ 65
        · rw [ite_eq_left (⟨c65,M'⟩ : w.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells w))]
          split_ifs <;> omega
        · rw [ite_eq_right (fun h : w.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells w) => c65 h.1)]
          split_ifs <;> omega

/-- **One call of a growth cell which stays at U-2 beside an inner cell which is there as well.** The counter comes to 2 and
stays there, when the outer cell lets it pass. -/
def toTwo (c : ℕ) : ℕ := if c = 2 then 0 else if c = 1 then 64 else if c = 0 then 131 else c-2

theorem gate_step (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member)
    (g : ∃ D, w.center.2.kind = .growth D) (at2 : w.center.2.repair.age.val = s.U-2) (stay : d.repair.age.val = s.U-2)
    (ready : armReady w) (wait : ¬armFollow w) :
    toTwo d.marchWait.val = 0 ∨ toTwo d.marchWait.val < toTwo w.center.2.marchWait.val := by
  obtain ⟨_,_,_,age⟩ := arm_motion call old live out
  have count := arm_clock call old live out
  have nm : w.center.2.kind ≠ .member := by obtain ⟨D,k⟩ := g; rw [k]; exact fun h => Kind.noConfusion h
  have ng : w.center.2.kind ≠ .germ := by obtain ⟨D,k⟩ := g; rw [k]; exact fun h => Kind.noConfusion h
  have lim := w.center.2.marchWait.isLt
  have p : p₁ = 132 := rfl
  by_cases big : 1 < w.center.2.marchWait.val
  · have turn : armTurn w := ⟨g,at2,big⟩
    have clock : d.marchWait.val = if armHold w then w.center.2.marchWait.val else w.center.2.marchWait.val-1 := by
      rw [count,marchClock,ite_eq_right (fun q : paidCut w => nm q.2.1),ite_eq_right (fun q : preparatory w => ng q.1),ite_eq_left turn]
      split_ifs
      · rfl
      · rcases wait_cases w.center.2.marchWait with ⟨c,_⟩|⟨c,_⟩|⟨_,_,c⟩
        · omega
        · omega
        · exact c
    by_cases two : w.center.2.marchWait.val = 2
    · left
      rw [clock,ite_eq_left (.inr ⟨two,wait⟩),two]
      rfl
    · right
      have free : ¬armHold w := by
        rintro (⟨_,h⟩|⟨h,_⟩)
        · exact h ready
        · exact two h
      rw [clock,ite_eq_right free]
      unfold toTwo
      split_ifs <;> omega
  · right
    have turn : ¬armTurn w := fun h => big h.2.2
    have clock : marchClock w = (movement w).2 := by
      rw [march_other w ng turn,ite_eq_right (fun q : paidCut w => nm q.2.1)]
    have cnt : d.marchWait.val = (movement w).2.val := by rw [count,clock]
    have age' : d.repair.age.val = (movement w).1.age.val := by rw [age]
    have ag : (cells w).center.age.val = w.center.2.repair.age.val := rfl
    unfold movement at age' cnt
    rcases march_cases (cells w) w.center.2.marchWait with ⟨c1,M,e⟩|⟨no,e1,e2⟩
    · rw [e] at age'
      have up := (plus_age M.2.1).1
      change d.repair.age.val = (plus (cells w).center).age.val at age'
      omega
    · rw [e2] at cnt
      rw [cnt]
      rcases (by omega : w.center.2.marchWait.val = 0 ∨ w.center.2.marchWait.val = 1) with c|c
      · rw [ite_eq_left c,c]
        decide
      · have M : ¬mayMarch (cells w) := fun M => no ⟨c,M⟩
        rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,M⟩,c]
        decide

end
end Gacs.Paper.SteadyBirth
