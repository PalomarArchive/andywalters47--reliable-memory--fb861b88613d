module

public import Gacs.Paper.Time19.PressureOrderedBefore

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {R a d : ℕ} {f : ℕ → ℕ}

theorem Stamp.prev {z : Stamp} (active : (z.later R a f).start < a+1) :
    z.start = (z.later R a f).start ∧ z.limit = (z.later R a f).limit := by
  let w := if a+2 = z.gate then z.changed (f a) else z
  have next : z.later R a f = w.roll R (a+1) := rfl
  have old : z.start = w.start ∧ z.limit = w.limit := by
    unfold w
    split <;> exact ⟨rfl,rfl⟩
  rw [next,Stamp.roll] at active ⊢
  by_cases eq : a+1 = w.limit
  · rw [ite_eq_left eq] at active
    exact (Nat.lt_irrefl _ active).elim
  rw [ite_eq_right eq]
  exact old

theorem Stamp.back (before : d ≤ a) (after : (Stamp.series R f a).start < d) :
    (Stamp.series R f d).start = (Stamp.series R f a).start ∧
    (Stamp.series R f d).limit = (Stamp.series R f a).limit := by
  induction a with
  | zero =>
    obtain rfl : d = 0 := by omega
    exact ⟨rfl,rfl⟩
  | succ a ih =>
    rcases before.eq_or_lt with eq|lt
    · rw [eq];exact ⟨rfl,rfl⟩
    have active := after.trans lt
    rw [Stamp.series] at active after ⊢
    obtain ⟨first,last⟩ := Stamp.prev active
    obtain ⟨x,y⟩ := ih (Nat.le_of_lt_succ lt) (first.trans_lt after)
    exact ⟨x.trans first,y.trans last⟩

theorem raw {s : Level} {x : Cell s} (live : (stamp x).start < x.age.val) :
    stamp x = rawStamp x := by
  by_cases fresh : x.age.val = x.stageEnd.val
  · have now : stamp x = ⟨x.age.val,x.age.val+s.plan.R*x.size.val,x.size.val⟩ := ite_eq_left fresh
    rw [now] at live
    exact (Nat.lt_irrefl _ live).elim
  exact ite_eq_right fresh

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
