module

public import Cont.Turned2
public import Cont.ExtinctC

/-! **The last two ages of an arm cell**, under the rule `armTurn` (the counter waits at U-2 for the neighbours).

`late`: the cell is at the last age, or at U-2 with one or two calls left. `after_low`: how a call can lead to one or two calls left.
`late_keep`: a late cell stays late, if its step at the last call is allowed. `Wave`: the joint facts on a row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s} {D : Bool}

/-- The last age, or the last two calls at the age before. -/
def lateCell (z : Control.D s) : Prop :=
  z.repair.age.val+1 = s.U ∨ (z.repair.age.val+2 = s.U ∧ 1 ≤ z.marchWait.val ∧ z.marchWait.val ≤ 2)

/-- One call of an arm cell at U-2, by the counter. -/
theorem turn_call (call : Follows w d) (g : w.center.2.kind = .growth D) (live : d.kind.live) (out : d.kind ≠ .member)
    (at2 : w.center.2.repair.age.val+2 = s.U) :
    (1 < w.center.2.marchWait.val → d.repair.age.val = w.center.2.repair.age.val ∧
      d.marchWait.val = if armHold w then w.center.2.marchWait.val else w.center.2.marchWait.val-1) ∧
    (w.center.2.marchWait.val = 1 → mayMarch (cells w) → d.repair.age.val+1 = s.U) ∧
    (w.center.2.marchWait.val ≤ 1 → d.repair.age.val+2 = s.U → 65 ≤ d.marchWait.val) := by
  have old := growth_live g
  have nm : w.center.2.kind ≠ .member := by rw [g]; exact fun h => Kind.noConfusion h
  have ng : w.center.2.kind ≠ .germ := by rw [g]; exact fun h => Kind.noConfusion h
  have age := (arm_motion call old live out).2.2.2
  have count := arm_clock call old live out
  have age' : d.repair.age.val = (movement w).1.age.val := by rw [age]
  have ag : (cells w).center.age.val = w.center.2.repair.age.val := rfl
  have base : ¬armTurn w → d.marchWait = (movement w).2 := fun off => by
    rw [count,march_other w ng off,ite_eq_right (fun q : paidCut w => nm q.2.1)]
  refine ⟨fun big => ?_,fun one ok => ?_,fun small same => ?_⟩
  · have turn : armTurn w := ⟨⟨D,g⟩,by omega,big⟩
    refine ⟨?_,?_⟩
    · rw [age']
      unfold movement
      rcases SteadyBirth.march_cases (cells w) w.center.2.marchWait with ⟨c1,_⟩|⟨_,e1,_⟩
      · omega
      · rw [e1]; exact ag
    · rw [count,marchClock,ite_eq_right (fun q : paidCut w => nm q.2.1),ite_eq_right (fun q : preparatory w => ng q.1),ite_eq_left turn]
      split_ifs
      · rfl
      · rcases wait_cases w.center.2.marchWait with ⟨c,_⟩|⟨c,_⟩|⟨_,_,c⟩
        · omega
        · omega
        · exact c
  · rw [age']
    unfold movement
    rcases SteadyBirth.march_cases (cells w) w.center.2.marchWait with ⟨_,_,e⟩|⟨no,_⟩
    · rw [e,(plus_age ok.2.1).1]
      omega
    · exact (no ⟨one,ok⟩).elim
  · have off : ¬armTurn w := fun q => by have := q.2.2; omega
    rw [base off]
    unfold movement at age' ⊢
    rcases SteadyBirth.march_cases (cells w) w.center.2.marchWait with ⟨_,ok,e⟩|⟨no,_,e⟩
    · rw [e,(plus_age ok.2.1).1] at age'
      omega
    · rw [e]
      split_ifs with c0 c1
      · omega
      · omega
      · exact (c1 ⟨by omega,fun ok => no ⟨by omega,ok⟩⟩).elim

/-- **How a call leads to one or two calls left.** -/
theorem after_low (call : Follows w d) (g : w.center.2.kind = .growth D) (live : d.kind.live) (out : d.kind ≠ .member)
    (at2 : d.repair.age.val+2 = s.U) (lo : 1 ≤ d.marchWait.val) (hi : d.marchWait.val ≤ 2) :
    w.center.2.repair.age.val+2 = s.U ∧
      ((w.center.2.marchWait.val = 2 ∧ (d.marchWait.val = 1 → armFollow w)) ∨
        (w.center.2.marchWait.val = 3 ∧ d.marchWait.val = 2 ∧ armReady w)) := by
  have ng : w.center.2.kind ≠ .germ := by rw [g]; exact fun h => Kind.noConfusion h
  obtain ⟨_,_,step,_⟩ := owed_step call (growth_live g) live out ng
  have cold := extension_cold call (growth_live g) live out
  have od : owed d = marchLeft d.marchWait := by unfold owed; rw [ite_eq_left cold]
  have same : w.center.2.repair.age.val+2 = s.U := by
    rcases step with e|⟨_,e⟩
    · omega
    · rw [od] at e
      unfold marchLeft at e
      split_ifs at e <;> omega
  obtain ⟨c1,_,c3⟩ := turn_call call g live out same
  refine ⟨same,?_⟩
  rcases Nat.lt_or_ge 1 w.center.2.marchWait.val with big|small
  swap
  · have := c3 small at2
    omega
  have e := (c1 big).2
  by_cases h : armHold w
  · rw [ite_eq_left h] at e
    rcases h with ⟨h,_⟩|⟨h,_⟩
    · omega
    · exact .inl ⟨h,fun one => by omega⟩
  · rw [ite_eq_right h] at e
    have : w.center.2.marchWait.val = 2 ∨ w.center.2.marchWait.val = 3 := by omega
    rcases this with two|three
    · exact .inl ⟨two,fun _ => by_contra fun no => h (.inr ⟨two,no⟩)⟩
    · exact .inr ⟨three,by omega,by_contra fun no => h (.inl ⟨three,no⟩)⟩

/-- **A late cell stays late**, if its step at the last call is allowed. -/
theorem late_keep (call : Follows w d) (g : w.center.2.kind = .growth D) (live : d.kind.live) (out : d.kind ≠ .member)
    (l : lateCell w.center.2)
    (ok : w.center.2.repair.age.val+2 = s.U → w.center.2.marchWait.val = 1 → mayMarch (cells w)) : lateCell d := by
  have ng : w.center.2.kind ≠ .germ := by rw [g]; exact fun h => Kind.noConfusion h
  obtain ⟨_,_,step,_⟩ := owed_step call (growth_live g) live out ng
  have cap : d.repair.age.val < s.U := d.repair.age.isLt
  rcases l with l|⟨l,lo,hi⟩
  · left
    omega
  obtain ⟨c1,c2,_⟩ := turn_call call g live out l
  rcases Nat.lt_or_ge 1 w.center.2.marchWait.val with big|small
  · obtain ⟨e1,e2⟩ := c1 big
    right
    split_ifs at e2 <;> omega
  · exact .inl (c2 (by omega) (ok l (by omega)))

/-- **Only a late cell comes to the last age.** -/
theorem before_last (call : Follows w d) (g : w.center.2.kind = .growth D) (live : d.kind.live) (out : d.kind ≠ .member)
    (top : d.repair.age.val+1 = s.U) : lateCell w.center.2 := by
  have ng : w.center.2.kind ≠ .germ := by rw [g]; exact fun h => Kind.noConfusion h
  obtain ⟨_,_,step,_⟩ := owed_step call (growth_live g) live out ng
  rcases step with e|⟨e,_⟩
  · exact .inl (by omega)
  have at2 : w.center.2.repair.age.val+2 = s.U := by omega
  obtain ⟨c1,_,_⟩ := turn_call call g live out at2
  refine .inr ⟨at2,?_⟩
  rcases Nat.lt_or_ge 1 w.center.2.marchWait.val with big|small
  · have := (c1 big).1
    omega
  by_contra none
  have age' : d.repair.age.val = (movement w).1.age.val := by rw [(arm_motion call (growth_live g) live out).2.2.2]
  have ag : (cells w).center.age.val = w.center.2.repair.age.val := rfl
  unfold movement at age'
  rcases SteadyBirth.march_cases (cells w) w.center.2.marchWait with ⟨c,_⟩|⟨_,e1,_⟩
  · omega
  · rw [e1] at age'
    omega

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {D : Bool}

/-- The counter of March of position i at date n. -/
def tWait (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) : ℕ :=
  (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2.marchWait.val

/-- Position i holds an arm cell at the last age, or at U-2 with one or two calls left. -/
def tLate (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) (i n : ℕ) : Prop :=
  tArm j z a N D i n ∧ lateCell (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2

/-- **The last ages pass along the row in order.** -/
structure Wave (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop where
  /-- outside a late cell the arm cell is late -/
  pass : ∀ i n, i+1 < j.s.Q → tLate j z a N D i n → tArm j z a N D (i+1) n → tLate j z a N D (i+1) n
  /-- inside a cell with one call left at U-2 the arm cell is at the last age -/
  turn : ∀ i n, i+1 < j.s.Q → tArm j z a N D (i+1) n → tAge j z a D (i+1) n+2 = j.s.U → tWait j z a D (i+1) n = 1 →
    tArm j z a N D i n → tAge j z a D i n+1 = j.s.U
  /-- no arm cell of the row is pinned -/
  cool : ∀ i n, tArm j z a N D i n → (cellAt j z a D i n).frozen.val = 0

theorem Wave.first {M : ℕ} (W : Wave j z a N D) (MN : M ≤ N) : Wave j z a M D := by
  have up : ∀ i n, tArm j z a M D i n → tArm j z a N D i n := fun i n x => ⟨x.1,x.2.1.trans MN,x.2.2⟩
  exact ⟨fun i n iQ x y => ⟨y,(W.pass i n iQ ⟨up _ _ x.1,x.2⟩ (up _ _ y)).2⟩,
    fun i n iQ x e w y => W.turn i n iQ (up _ _ x) e w (up _ _ y),fun i n x => W.cool i n (up _ _ x)⟩

end
end Gacs.Paper.SteadyBirth
