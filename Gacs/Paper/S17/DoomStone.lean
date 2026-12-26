module

public import Gacs.Paper.S17.DieBudget

/-! §17.2 → avoid a premature 14.3 Doomed call or Finish. Count both signs of Heal-sync, including backward moves, the program decision and every permitted field repair. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Control
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- Count a smaller reserve near either end of the safe
Doomed age range. Backward modular corrections are included.
An unmarked member starts with a full colony's reserve. -/
def doomRoom (x : Cell s) : ℕ :=
  if x.doomed then min s.Q (min x.age.val (s.U-2*s.Q-x.age.val)) else s.Q

/-- The Age = process decision is well inside the range,
for every layout in the construction. -/
theorem decision_room (s : Level) :
    s.Q ≤ s.process ∧ s.process+s.Q ≤ s.U-2*s.Q := by
  have q := stages s
  have k := s.plan.positive
  have p := s.plan.large
  have l : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have a : 1 ≤ s.plan.K*s.plan.R*s.next.P := Nat.one_le_iff_ne_zero.mpr
    (by positivity)
  have c := Nat.mul_le_mul_right s.Q a
  rw [one_mul] at c
  constructor
  · exact c.trans (show s.plan.K*s.plan.R*s.next.P*s.Q ≤ s.process from le_add_self)
  unfold Level.U Level.stop Level.growing
  omega

/-- Away from an endpoint, a signed synchronization
adjustment is a single ordinary integer step. -/
theorem adjust_room (a : Age s) (k : Bool) (left : 0 < a.val) (right : a.val+1 < s.U) :
    (adjust a (sign k)).val ≤ a.val+1 ∧ a.val ≤ (adjust a (sign k)).val+1 := by
  have : NeZero s.U := ⟨by omega⟩
  cases k with
  | false =>
    have eq : (a.val:ZMod s.U) + ((-1:ℤ).sign:ZMod s.U) = ((a.val-1:ℕ):ZMod s.U) := by
      rw [Nat.cast_sub left,Nat.cast_one,show (-1:ℤ).sign = -1 by decide]
      simp [sub_eq_add_neg]
    simp only [adjust,sign,Bool.false_eq_true,ite_false,eq,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : a.val-1 < s.U)]
    omega
  | true =>
    have eq : (a.val:ZMod s.U) + ((1:ℤ).sign:ZMod s.U) = ((a.val+1:ℕ):ZMod s.U) := by
      rw [Nat.cast_add,Nat.cast_one,show (1:ℤ).sign = 1 by decide]
      simp
    simp only [adjust,sign,ite_true,eq,ZMod.val_natCast,Nat.mod_eq_of_lt right]
    omega

/-- In the interior, neither a pending March nor an active
Heal-sync changes Age by more than one per committed call. -/
theorem one_adjust (i : Ten.Input (Control.S s)) (a : 0 < (cells i).center.age.val)
    (b : (cells i).center.age.val+1 < s.U) :
    (ageOut i).val ≤ (cells i).center.age.val+1 ∧
      (cells i).center.age.val ≤ (ageOut i).val+1 := by
  unfold ageOut
  split
  · unfold rephase
    split
    · split
      · exact adjust_room _ _ a b
      exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    exact ⟨Nat.le_succ _,Nat.le_succ _⟩
  unfold movement marchStep
  dsimp only
  split
  · rename_i q
    rw [(plus_age q.2.2.1).1]
    omega
  exact ⟨Nat.le_succ _,Nat.le_succ _⟩

/-- One live step pays at most one unit of this reserve,
regardless of the contents of the decision register. All
live letters are covered so the same estimate can be used
for an arriving colony arm. -/
theorem doom_paid (f : Control.Follows i z) (a : i.center.2.kind.live)
    (b : z.kind.live) :
    doomRoom i.center.2.core.val ≤ doomRoom z.core.val + 1 := by
  have age := congrArg Head.age (f.head b.1)
  have fate := congrArg Head.doomed (f.head b.1)
  change doomRoom (cells i).center ≤ _
  rcases (f.survivor a b).2 with ⟨_,e⟩|⟨_,safe,e⟩
  · rw [e] at age fate
    change z.core.val.age = ageOut i at age
    change z.core.val.doomed = if decision i then i.center.2.result.doomed
      else headDoom i at fate
    unfold doomRoom
    rw [age,fate]
    have q := (stages s).1
    by_cases cut : decision i
    · obtain ⟨l,k⟩ := decision_room s
      rw [←cut.1] at l k
      obtain ⟨lo,hi⟩ := one_adjust i (by omega) (by omega)
      split_ifs <;> omega
    rw [ite_eq_right cut]
    by_cases transfer : doomPhase s (cells i).center.age.val
    · have l := transfer.2.1
      have u := transfer.2.2
      obtain ⟨lo,hi⟩ := one_adjust i (by omega) (by omega)
      split_ifs <;> omega
    by_cases clean : cleared i
    · rw [headDoom_cleared i clean]
      simp only [Bool.false_eq_true,ite_false]
      split_ifs <;> omega
    by_cases fresh : (cells i).center.age.val = 0 ∨ (cells i).center.age.val = s.U-1
    · by_cases marked : (cells i).center.doomed = true
      · rw [ite_eq_left marked]
        omega
      have old := Bool.eq_false_iff.mpr marked
      have clear := headDoom_false i ((retained i transfer).trans old)
      rw [ite_eq_right marked,clear]
      simp
    rw [headDoom_nonzero i (fun h => fresh (.inl h)) (fun h => fresh (.inr h)) clean,retained i transfer]
    by_cases dead : (cells i).center.doomed = true
    · rw [ite_eq_left dead,ite_eq_left dead]
      by_cases low : 0 < (cells i).center.age.val
      · by_cases hi : (cells i).center.age.val+1 < s.U
        · have w := one_adjust i low hi
          omega
        omega
      omega
    rw [ite_eq_right dead,ite_eq_right dead]
    omega
  rw [e] at fate
  change z.core.val.doomed = (cells i).center.doomed at fate
  have c : (cells i).center.doomed ≠ true := fun q => safe (.inl q)
  simp [doomRoom,fate,c]

/-- Only a renewed member can be pulled back across age zero. -/
theorem climb (i : Ten.Input (Control.S s)) (off : ¬(i.center.2.kind = .member ∧ (cells i).center.age.val = 0)) :
    (ageOut i).val ≤ (cells i).center.age.val+1 := by
  by_cases low : 0 < (cells i).center.age.val
  · by_cases hi : (cells i).center.age.val+1 < s.U
    · exact (one_adjust i low hi).1
    have := (ageOut i).isLt
    omega
  have idle : ¬(i.center.2.kind = .member ∧ (cells i).center.frozen.val ≠ 0) :=
    fun h => off ⟨h.1,by omega⟩
  rw [ageOut,ite_eq_right idle]
  unfold movement marchStep
  dsimp only
  split
  · rename_i q
    rw [(plus_age q.2.2.1).1]
  exact Nat.le_succ _

/-- The calls left before a retiring letter can reach its last age. -/
def tailRoom (x : Cell s) : ℕ :=
  if x.doomed then min s.Q (s.U-2*s.Q-x.age.val) else s.Q

/-- No live call spends more than one unit, even with a pull across age zero:
that call clears the order to retire. -/
theorem tail_paid (f : Control.Follows i z) (a : i.center.2.kind.live)
    (b : z.kind.live) :
    tailRoom i.center.2.core.val ≤ tailRoom z.core.val + 1 := by
  have age := congrArg Head.age (f.head b.1)
  have fate := congrArg Head.doomed (f.head b.1)
  change tailRoom (cells i).center ≤ _
  rcases (f.survivor a b).2 with ⟨_,e⟩|⟨_,safe,e⟩
  · rw [e] at age fate
    change z.core.val.age = ageOut i at age
    change z.core.val.doomed = if decision i then i.center.2.result.doomed
      else headDoom i at fate
    unfold tailRoom
    rw [age,fate]
    have q := (stages s).1
    by_cases cut : decision i
    · obtain ⟨l,k⟩ := decision_room s
      rw [←cut.1] at l k
      obtain ⟨lo,hi⟩ := one_adjust i (by omega) (by omega)
      split_ifs <;> omega
    rw [ite_eq_right cut]
    by_cases new : (i.center.2.kind = .member ∧ (cells i).center.age.val = 0)
    · rw [headDoom_zero i new.1 new.2]
      simp only [Bool.false_eq_true,ite_false]
      split_ifs <;> omega
    have up := climb i new
    by_cases transfer : doomPhase s (cells i).center.age.val
    · have u := transfer.2.2
      split_ifs <;> omega
    by_cases mark : headDoom i = true
    · have old := (retained i transfer).symm.trans (headDoom_true i mark)
      rw [ite_eq_left old,ite_eq_left mark]
      omega
    rw [ite_eq_right mark]
    split_ifs <;> omega
  rw [e] at fate
  change z.core.val.doomed = (cells i).center.doomed at fate
  have c : (cells i).center.doomed ≠ true := fun q => safe (.inl q)
  simp [tailRoom,fate,c]

end
end Gacs.Paper.Seventeen
