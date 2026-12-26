module

public import Gacs.Paper.Gap15.Sender
public import Gacs.Paper.Gap15.DebtGate

/-! G, §15.16. Reduce repayment of a cleared donor to an explicit interruption in the swept time interval. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}
variable {x : ℤ} {u v t : Time} {m i : ℕ} {d : Protocol p}
namespace Boundary

/-- Observations on the swept strip and its ports, together
with local implementation contracts. No requirement that
an opposing arm is contiguous, short, or has protected parents. -/
structure Observations (b : Boundary p n) : Prop where
  exit : b.Exit 0
  rival : b.Rival 0
  check : ∀ i ≤ n, ∀ x, mesh s (b.bay 0 i) x →
    ∀ t ∈ Set.Icc (b.time 0) (b.time (i+1)),
    viewed A x t ∧ ∀ j, viewed A (near A x j) t

/-- The literal 14.22 clearing assignment and the lower
bounds on all 14.2 invocations are separate from observations. -/
structure StripTest (b : Boundary p n) (d : Protocol p) : Prop extends Observations b where
  control : p.controls
  timed : Timed d.kill

/-- A concrete opportunity to lose a debit: last clearance
in a live member, followed by an unmarked grant from the same
life. The interrupting side and time are part of the evidence. -/
def resupply (b : Boundary p n) :=
  ∃ x i z r t j, inside (b.strip healSpan) x ∧ b.time 0 ≤ i ∧
    r ≤ t ∧ t ≤ b.endTime ∧ (∀ q ∈ Set.Icc i t, belonging A (b.baseHere 0) x q) ∧
    offersAt p x t ∧ Reopen p x i z r ∧ neighborsAt A x j i ∧
    loadAt p ⟨near A x j,i⟩ ≤ loadAt p ⟨x,i⟩ ∧ (interruption A x i r j ∨ loadAt p ⟨x,r⟩ = 0)

namespace Observations
variable (c : b.Observations)

include c in
/-- The right-hand half begins at the first point outside
the central reversal band. Every later interloper is strictly
inside the colony, with an available right address. -/
theorem ordinary (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (loc : inside (b.strip healSpan) x) (fit : baseAt A ⟨x,t⟩ = b.baseHere 0) :
    center s+(delta:ℤ) < addrAt A ⟨x,t⟩ ∧ 0 < addrAt A ⟨x,t⟩ ∧
    addrAt A ⟨x,t⟩ + 1 < s.Q := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have left' := farSide start loc.1 fit
  have eq : x-addrAt A ⟨x,t⟩*s.B = b.site n-addrAt A (b.edge 0)*s.B := fit
  have h : addrAt A ⟨x,t⟩ < addrAt A (b.edge 0) :=
    (mul_lt_mul_iff_of_pos_right pos).mp (by have k : x < b.site n := loc.2; omega)
  have k := c.exit.inner.2
  refine ⟨left',?_,by omega⟩
  unfold center at left'
  omega

include c in
/-- Specialize all input-column tests to any earlier
segment, including segments revisited by the primary front. -/
theorem halo' (e : i ≤ n) : halo A (b.bay 0 i) (b.time 0) (b.time (i+1)) :=
  fun x y j t h => (c.check i e x y t h).2 j

end Observations

namespace StripTest
variable (c : b.StripTest d)
include c in
/-- If a renewed grant comes from a cleared counter, identify
the actual paired neighbor and the obstruction at the next
observation. Otherwise the payer still has its birth count. -/
theorem intact (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (e : i ≤ n) (loc : inside (b.strip healSpan) x) (mesh' : mesh s (b.bay 0 i) x)
    (lt : b.time 0 ≤ v) (l : v ≤ t) (q : t ≤ b.time (i+1))
    (r : Resident p x v t) (all : ∀ z ∈ Set.Icc v t, belonging A (b.baseHere 0) x z)
    (f : offersAt p x t) :
    loadAt p ⟨x,t⟩ = loadAt p ⟨x,v⟩ ∨ b.resupply := by
  have k := c.check i e x mesh'
  rcases r.inherit l (k t ⟨lt.trans l,q⟩).1 (c.rival.ready.trans (lt.trans l))
    f.1 f.2 with unchanged|⟨a,z,y,early,late,again⟩
  · exact Or.inl unchanged.2
  have bounds := (c.ordinary start loc (all a
    ⟨early.le,again.before.le.trans (again.after.trans late)⟩).1).2
  have young := lt.trans early.le
  have tests (j : Bool) : checkedSwitches A (near A x j) a y := by
    intro b₀ u₀ _
    have obs := (k b₀ ⟨young.trans u₀.1.le,u₀.2.trans (late.trans q)⟩).2 j
    exact arm_self A.M (obs _ le_rfl (lt_add_of_pos_right _
      (A.M.P.pos.trans_le A.M.P.ordered))).2
  obtain ⟨j,u₀,m,g⟩ := again.obstacle
    (all _ ⟨early.le,again.before.le.trans (again.after.trans late)⟩).2
    bounds.1 bounds.2 r.ground c.timed d.ratio tests
  exact Or.inr ⟨x,a,z,y,t,j,loc,young,late,
    q.trans (b.time_mono le_rfl (Nat.succ_le_succ e)),
    fun _ h => all _ ⟨early.le.trans h.1,h.2⟩,f,again,u₀,m,g⟩
end StripTest
end Boundary

end
end Gacs.Paper.Gap15
