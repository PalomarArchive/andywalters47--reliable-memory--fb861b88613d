module

public import Gacs.Paper.S20.AttributionRow

/-! §20.6 → §21.8. On an uncovered pitch the upper control test
forces two distinct dated bodies facing the gap. Their observation
dates may differ. No overlap in time is inferred from the spatial test. -/

@[expose] public section

namespace Gacs.Paper.Twenty.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ)

/-- An actual upper observation in the charged recent interval. -/
def seenAt (z : ℤ) (r : Time) := recent b.plan (n+1) a r ∧ live q w (n+1) r z

def bare : Prop :=
  ∀ z r, seenAt q w n a z r → z ≤ x → z+(B b.plan.R (n+1):ℤ)-B b.plan.R n < x

/-- The remaining pitch lies strictly beyond the last base on the
left and strictly before the first base on the right. -/
structure Facing (l u : ℤ) (r t : Time) : Prop where
  left : seenAt q w n a l r
  right : seenAt q w n a u t
  past : l+(B b.plan.R (n+1):ℤ)-B b.plan.R n < x
  before : x < u
  separation : u-l < 2*(B b.plan.R (n+1):ℤ)

/-- Case split at the *first* unit translation of the upper observation
tile that sees a base to the right. This only uses upper control on
the paid interval. -/
theorem facing (top : controlledUp (scheme q) w n x a) (empty : bare q w n x a) :
    ∃ l u r t, Facing q w n x a l u r t := by
  let W : ℤ := B b.plan.R (n+1)
  let D : ℤ := B b.plan.R n
  have b₀ : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (Eleven.step b.plan.large n).bigW
  have big : 23*D ≤ W := by dsimp [D,W];exact_mod_cast b₀
  have dpos : 0 < D := by dsimp [D]; exact_mod_cast (scales_pos b.plan.large n).1
  have wpos : 0 < W := by omega
  let start := x-W
  have cover (k : ℤ) (lo : start ≤ k) (hi : k ≤ x+D) :
      ∃ z r, seenAt q w n a z r ∧ |z-k| < W := by
    have paid : downArea b.plan n x k := by
      unfold downArea trickleReach
      change 2*|k-x| ≤ 3*W+4*D
      dsimp [start] at lo
      rw [abs_eq_max_neg]
      omega
    obtain ⟨r,date,z,v,inTile,showing⟩ := (top k paid).2
    exact ⟨z,r,⟨date,(shown_letter q w _ showing).1⟩,inTile⟩
  let p (i : ℕ) := ∃ u t, seenAt q w n a u t ∧ |u-(start+i)| < W ∧ x < u
  have endpt : p (W+D).toNat := by
    obtain ⟨u,t,obs,near⟩ := cover (x+D) (by dsimp [start];omega) le_rfl
    refine ⟨u,t,obs,?_,?_⟩
    · rwa [show start+((W+D).toNat:ℤ) = x+D by dsimp [start];omega]
    · by_contra! z
      have y : u+W-D < x := empty u t obs z
      rw [abs_lt] at near
      omega
  have yes : ∃ i, p i := ⟨_,endpt⟩
  let i := Nat.find yes
  obtain ⟨u,t,obs,near,hx⟩ := show p i from Nat.find_spec yes
  rw [abs_lt] at near
  have pos : 0 < i := by dsimp [start] at near; omega
  have cap : i ≤ (W+D).toNat := Nat.find_min' yes endpt
  obtain ⟨l,r,eye,nearby⟩ := cover (start+((i-1:ℕ):ℤ)) (by omega)
    (by dsimp [start];omega)
  have le : l ≤ x := le_of_not_gt fun h =>
    Nat.find_min yes (show i-1 < i by omega) ⟨l,r,eye,nearby,h⟩
  refine ⟨l,u,r,t,eye,obs,empty l r eye le,hx,?_⟩
  change u-l < 2*W
  rw [abs_lt] at nearby
  omega

end
end Gacs.Paper.Twenty.Attribution
