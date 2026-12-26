module

public import Gacs.Paper.Uniform.LiveLocalRest

/-! §18.5. All unrelated local endpoints stay put. This
also covers a stationary aligned copy and the reset step,
without constraints on old stamps or the executed mutation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {L : Place} {k : ℕ}

variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

namespace quietPort
variable {o : Orders} (f : quietPort o L)
include f

theorem act (off : L ≠ .bank k) (u : Act) : quietPort (o.act k u) L := by
  cases L with
  | stack _ => exact f
  | bank a =>
    have g : a ≠ k := fun e => off (e ▸ rfl)
    exact ⟨f.1,(Quiet.act _ _ _ g).trans f.2⟩

theorem take (off : L ≠ .bank k) (u : Ref) : quietPort (o.take k u) L := by
  cases L with
  | stack _ => rcases u with ⟨_|_,_⟩ <;> exact f
  | bank a =>
    have g : a ≠ k := fun e => off (e ▸ rfl)
    exact ⟨by rcases u with ⟨_|_,_⟩ <;> exact f.1,(Quiet.take _ _ _ g).trans f.2⟩

theorem into (off : L ≠ .bank k) (w : ℕ) : quietPort {o with put := some (w,k)} L := by
  cases L with
  | stack _ => exact f
  | bank a => exact ⟨by simp;exact fun e => off (e ▸ rfl),f.2⟩

theorem fromStack (a : Allocated s L) (off : L ≠ .stack s.next.P) (w z : ℕ) :
    quietPort {o with get := some (w,z)} L := by
  cases L with
  | stack j => exact (off (congrArg Place.stack a)).elim
  | bank _ => exact f

omit f in
theorem inner (a : Allocated s L) (c : Copy) : L ≠ .bank c.inner ∧ L ≠ .bank (c.inner+1) := by
  have high : 60 ≤ c.inner := by unfold Copy.inner;cases c.travel <;> decide
  constructor <;> intro g <;> rw [g] at a
  · exact high.not_gt a
  exact (high.trans (Nat.le_succ _)).not_gt a

theorem write (a : Allocated s L) (c : Copy) (m : Mutation) :
    quietPort (c.write m o) L := by
  cases m with
  | keep => exact f
  | clear => exact f.act (inner a c).1 _
  | post z =>
    simp only [Copy.write]
    split
    · exact f.into (inner a c).1 _
    exact f.take (inner a c).1 _
  | move z k => exact f.take (inner a c).1 (some (!c.travel),k)

theorem dispatch (a : Allocated s L) (c : Copy) (m : Mutation) (b : Bool) :
    quietPort (c.dispatch m b o) L := by
  cases m <;> simp only [Copy.dispatch] <;> exact f.write a c _

theorem receive (a : Allocated s L) (b : Allocated s c.dst.place)
    (off : L ≠ c.dst.place) (x : ℕ) (z : Letter) : quietPort (c.receive x z o) L := by
  unfold Copy.receive
  split
  · exact f
  split
  · exact f
  split
  next w e =>
    rw [e] at b off
    exact f.fromStack a (show L ≠ .stack s.next.P from (show w = s.next.P from b) ▸ off) _ _
  next j e =>
    rw [e] at off
    exact f.take off (none,c.inner)

theorem aligned (a : Allocated s L) (b : Allocated s c.dst.place) (off : L ≠ c.dst.place)
    (x : ℕ) : quietPort (c.aligned x o) L := by
  unfold Copy.aligned
  split
  · exact f
  split
  next z y _ e => rw [e] at off;exact f.take off (none,z)
  next z y _ e => rw [e] at off;exact f.into off _
  next z w _ e =>
    rw [e] at b off
    exact f.fromStack a (show L ≠ .stack s.next.P from (show w = s.next.P from b) ▸ off) _ _
  exact f

theorem step {l : Leg} (a : Allocated s L) (b : Allocated s l.route.dst.place)
    (off : L ≠ l.route.dst.place) (u : Ten.Input Courier) :
    quietPort (l.route.remember (l.step s.next u o).2) L := by
  apply act _ (inner a l.route).2
  unfold Leg.step
  dsimp only
  split_ifs
  · exact f
  · exact f.act (inner a _).1 _
  · exact f.aligned a b off _
  exact (f.dispatch a _ _ _).receive a b off _ _

end quietPort
end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

