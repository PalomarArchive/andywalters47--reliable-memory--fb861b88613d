module

public import Gacs.Paper.S17.FamilyMark

/-! G → F. In the first surviving class a genuinely missing pitch sets an explicit deadline for the physical retreat of that class. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Remaining lifetime charge for a marked exposed segment,
including both incomplete endpoint dwells. -/
def killTime (s : Level) (n : ℕ) : Time := n*(6000*s.high)

theorem killStep (s : Level) (u : Time) (n : ℕ) :
    u+killTime s (n+1) = u+killTime s n+6000*s.high := by
  unfold killTime
  rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

namespace RimTests
variable (w : RimTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- After all the permitted marking intervals, a remaining
member has been there continuously since the indicated date.
There can be no later replacement from the same root. -/
theorem settledClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (done : t ≤ b) (here : Heir p (ray s y j) o (startRim s a) i t q) :
    family p (ray s y j) o (startRim s a) i q v t := by
  have paid : beginRim s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift d clk (here.distance.1.trans limit) paid done here).resolve_right ?_
  rintro ⟨z,late,reach,older,notYet⟩
  have now : u+markTime s q ≤ z :=
    le_of_add_le_add_right ((le_self_add.trans ((markStep s u q).trans cut)).trans reach.le)
  have width := older.distance.1
  have ready := (add_le_add_right (markMono s (show q-(i+1)+1 ≤ q by omega)) u).trans now
  exact Bool.false_ne_true (notYet.symm.trans
    (w.markedClass d law clk orders clear limit warm (late.le.trans done) older
      (show i+1+(q-(i+1)) = q by omega) ready))

/-- An absence after the grant deadline propagates one
coordinate per marked Die budget toward the center.
Exposure follows from absence on the outward side alone. -/
theorem recedes (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬belonging A o y v)
    (late : v+killTime s i ≤ t) (done : t ≤ b) :
    ¬Heir p (ray s y j) o (startRim s a) i t q := by
  have uv := (le_self_add.trans cut : u ≤ v)
  induction i generalizing t with
  | zero =>
    intro h
    have g := w.settledClass d law clk orders clear limit warm cut done h
    have act := (g v ⟨le_rfl,le_self_add.trans late⟩).current.2
    exact miss (by simpa [ray] using act)
  | succ i ih =>
    intro h
    have pos := h.distance.1
    have g := w.settledClass d law clk orders clear limit warm cut done h
    rw [killStep] at late
    have sub : v ≤ v+killTime s i := le_self_add
    apply (w.service law clk (pos.trans limit) ((warm.trans uv).trans sub) done
      (q:=q) (fun z k => g z ⟨sub.trans k.1,k.2⟩)).dies _ _ late
    · intro z h
      have time : u+markTime s (q-(i+1)+1) ≤ z :=
        (add_le_add_right (markMono s (by omega : q-(i+1)+1 ≤ q+1)) _).trans
          (cut.trans (sub.trans h.1))
      exact w.markedClass d law clk orders clear limit warm (h.2.trans done)
        (g z ⟨sub.trans h.1,h.2⟩) (by omega : i+1+(q-(i+1)) = q) time
    intro z k
    have zz := sub.trans k.1
    have seen := w.leastClass d clk orders clear limit warm
      ⟨uv.trans zz,k.2.trans done⟩ (g z ⟨zz,k.2⟩)
    exact seen.resolve_right (fun l => ih k.1 (k.2.trans done) l.1)

/-- A whole root class is permanently absent by its price,
regardless of any reoccupation by a more distant root. -/
theorem extinct (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (cut : u+markTime s (q+1) ≤ v)
    (miss : ¬belonging A o y v) :
    gone p (ray s y j) o a b (v+killTime s q) (q+1) := by
  intro m less i t past done h
  rcases (Nat.le_of_lt_succ less).lt_or_eq with l|l
  · exact clear _ l i t (le_self_add.trans (cut.trans (le_self_add.trans past))) done h
  subst m
  have time : v+killTime s i ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.distance.1)
      (show 0 ≤ 6000*s.high from zero_le)) _).trans past
  exact w.recedes d law clk orders clear limit warm cut miss time done h

end RimTests

end
end Gacs.Paper.Seventeen.Locus
