module

public import Gacs.Paper.S17.LayerClock

/-! G → F. Derive the deadline for all grants in a fixed surviving class from the coupled Rule 14.22 marking clock. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Measured mark cost including the possible outstanding
issuer read, in actual upper dwells. -/
def markTime (s : Level) (n : ℕ) : Time := n*(3200010*s.high)

/-- Each new donor search has room for the observation lead
and all required writes before its endpoint. -/
theorem markStep (s : Level) (u : Time) (n : ℕ) :
    u+markTime s n+s.high+3200007*s.high ≤ u+markTime s (n+1) := by
  unfold markTime
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_assoc (_+_),←one_add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- More generation charges can only increase the deadline. -/
theorem markMono (s : Level) (g : i ≤ m) : markTime s i ≤ markTime s m :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) zero_le

namespace RimTests
variable (w : RimTests A o y j a b)
include w

/-- The entire life used in the service estimate comes from
the grant class. Thus the ordinary table applies throughout. -/
theorem service (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (k : i ≤ 75) (warm : beginRim s a ≤ u) (done : t ≤ b)
    (h : family p (ray s y j) o (startRim s a) i q u t) :
    ServiceArc p ((ray s y j).place i) u t := by
  have bound : i ≤ 120 := by omega
  have col := w.columns i bound
  exact ⟨col.ground,col.high,law,clk.active,fun z d => (h z d).current.2.2,
    fun z d => w.see i bound z
      ⟨(show a ≤ beginRim s a from le_self_add).trans (warm.trans d.1),d.2.trans done⟩⟩

variable (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include d law clk orders

/-- Start with the inward root. Each outward grant must be
made before the giver has been marked, and the child in
turn is marked within one additional service interval.
The disputed coordinate itself is not required to mark. -/
theorem markedClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (done : t ≤ b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime s (n+1) ≤ t) :
    (p.repair (A.h ((ray s y j).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.distance.1.trans limit
    have allowance := (markStep s u _).trans late
    have step (d : Time) (_cost : u+d+s.high+3200007*s.high ≤ t) :
        family p (ray s y j) o (startRim s a) (i+1) q (u+d+s.high) t ∨
        ∃ v, v < t ∧ u+d+s.high < v+s.high ∧
          Heir p (ray s y j) o (startRim s a) (i+1+1) v q ∧
          (p.repair (A.h ((ray s y j).place (i+1+1)) v)).decaying = false :=
      w.priorOrGift ‹Protocol p› clk cnt ((warm.trans le_self_add).trans le_self_add) done here
    rcases step _ allowance with run|raised
    · apply (w.service law clk cnt ((warm.trans le_self_add).trans le_self_add)
        done run).marked _ allowance
      intro z h
      have now : z ∈ Set.Icc u b :=
        ⟨(le_self_add.trans le_self_add).trans h.1,h.2.trans done⟩
      exact (w.leastClass d clk orders clear limit warm now (run _ h)).imp_right And.right
    obtain ⟨v,early,long,prior,open'⟩ := raised
    have time := (lt_of_add_lt_add_right long).le
    first
    | have := prior.distance.1; omega
    | rename_i ih
      exact False.elim <| Bool.false_ne_true (open'.symm.trans
        (ih (early.le.trans done) prior (by omega) time))

end RimTests

end
end Gacs.Paper.Seventeen.Locus
