module

public import Gacs.Paper.S17.RidgePersist
public import Gacs.Paper.S17.RephaseRead

/-! §17.2. Extract pending signs from the actual three possible member writes. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
open Locus
variable {X Y : ℕ → Marked s} {a b : ℕ → ℤ} {r : Bool} {k n i l N : ℕ}

/-- A change read before the first true contact has to be marked.
The physical argument below supplies this only for changed writes. -/
def warms (X Y : ℕ → Marked s) (r : Bool) (N : ℕ) :=
  ∀ k, k < N → (X (k+1)).age ≠ (X k).age →
    ∀ l, l ≤ k → k ≤ l+2 → (∀ i, l ≤ i → i ≤ k → X i = X l) →
    (∀ i, i ≤ l → ¬siblings (X i).toCell (Y i).toCell r) → hadMark X l

/-- At a synchronized write the mark is nonzero. -/
theorem sync_mark {v : Ten.Input (Marked s)} {d : Bool → Depth} (call : moves v d) :
    v.center.frozen.val ≠ 0 := by
  obtain ⟨_,p,_⟩ := call
  exact has_sign p

/-- Express the shift of any member's height in the coordinates of the old read. -/
theorem order_motion (p : Order X Y a r i k 2)
    (here : a k = a i) (eq : X k = X i) (old : (X (k+1)).addr = (X i).addr) :
    (levels X a (k+1) = levels X a k + 2 ∧ ¬negative X i) ∨
    (levels X a (k+1) = levels X a k - 2 ∧ negative X i) := by
  unfold levels height centerDist negative down
  rw [eq,here,old]
  cases p with
  | sync d z same _ call age =>
    have w := sync_mark call
    rw [same] at w
    rw [age]
    cases (X i).raise
    · exact Or.inr ⟨by simp [sign]; omega,w,rfl⟩
    · exact Or.inl ⟨by simp [sign]; omega,by simp⟩
  | advance _ _ _ _ _ _ age free | finish _ _ _ age _ free =>
    have w := free i le_rfl le_self_add
    unfold hadMark at w
    rw [age]
    left
    exact ⟨by omega, fun z => w z.1⟩

/-- Every signed motion has the joint-observation bounds, even when
the call began before the physical columns first touched. -/
theorem as_tilt (h : Heard X Y a b r 2 N) (d : k < N)
    (l : i ≤ k) (lag : k ≤ i+2) (held : ∀ z, i ≤ z → z ≤ k → X z = X i ∧ a z = a i)
    (e : (X (k+1)).addr = (X i).addr) (p : Order X Y a r i k 2)
    (raw : ¬linked (levels X a i) (levels Y b i) → hadMark X i) :
    Tilt (levels X a) (levels Y b) (negative X) (negative Y) (hadMark X) 2 i k := by
  obtain ⟨eq,z⟩ := held k l le_rfl
  have m := order_motion p z eq e
  refine ⟨l,lag,?_,?_,?_,?_,raw,?_,?_⟩
  · intro j u v
    obtain ⟨g,f⟩ := held j u v
    unfold levels negative hadMark
    rw [g,f]
    exact ⟨rfl,Iff.rfl,Iff.rfl⟩
  · exact m.imp And.left And.left
  · intro w
    rcases m with v|v
    · exact v.2
    have := v.1
    omega
  · intro w
    rcases m with v|v
    · have := v.1
      omega
    exact v.2
  · intro v w
    exact (check_order h d l lag held e p v).2.2 (sub_pos.mpr w)
  · intro v w
    exact ((check_order h d l lag held e p v).2.1.minus (sub_neg.mpr w)).2

end Seam

end
end Gacs.Paper.Seventeen
