module

public import Gacs.Paper.S17.Bilateral
public import Gacs.Paper.S17.Colony

/-! 17.2 → Crossing.steady. Transport the actual, unreduced address from a retained shoulder to every observed member, using only the tested history. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- All possible lattice sites of this one colony. The physical spacing
is the one used in the actual lower history. -/
def rimSpace (A : Scene s S D) (o : ℤ) := {x | ∃ i, i < s.Q ∧ x = baseAt A o i}

/-- The old surviving members are exactly the two shoulders and have
the prescribed addresses and adjacent links. No member arriving later
has an address, origin or lifetime stipulated here. -/
structure OldRow (A : Scene s S D) (o : ℤ) (rim : Rims s) (a : Time) : Prop where
  visible : ∀ i, i < s.Q → (member A (baseAt A o i) a ↔ i < rim.L ∨ rim.R ≤ i)
  placed : ∀ i, i < s.Q → member A (baseAt A o i) a → (row A o a i).addr.val = i
  links : ∀ i, i+1 < s.Q → i+1 < rim.L ∨ rim.R ≤ i → joint A o a i

/-- Different positions of the same colony are different physical sites. -/
theorem base_unique {k : ℕ} (eq : baseAt A o i = baseAt A o k) : i = k := by
  have width : 0 < (A.M.B:ℤ) := by exact_mod_cast A.M.width
  exact_mod_cast (mul_right_cancel₀ width.ne' (add_left_cancel eq) : (i:ℤ) = k)

/-- The actual physical neighbor in the increasing direction. -/
theorem forward_site (A : Scene s S D) (o : ℤ) (i : ℕ) :
    near A (baseAt A o i) true = baseAt A o (i+1) := by
  simp [Gap15.near,Ten.shift,baseAt]
  ring

/-- The actual physical neighbor in the decreasing direction. -/
theorem prior_site (A : Scene s S D) (o : ℤ) (i : ℕ) :
    near A (baseAt A o (i+1)) false = baseAt A o i := by
  simp [Gap15.near,Ten.shift,baseAt]
  ring

namespace RepairInterval
variable (r : RepairInterval A Y a t) (p : Protocol f)
include r p

/-- At a valid observation a member has its true address as its residue.
The test sees through the last lower-level switch. -/
theorem as_index (x₀ : x ∈ Y) (ab : a ≤ b) (bt : b ≤ t) (m : member A x b) :
    index (atCell A ⟨x,b⟩).toHead = (atCell A ⟨x,b⟩).addr.val := by
  have h : (atCell A ⟨x,b⟩).kind = .member := m
  have e := (r.tests _ x₀).legal r.ground p.table (Or.inl rfl) ab bt (by rw [h]; trivial)
  have inside := (inner_iff x _).mp ((placed x _ e).1 h)
  exact Int.emod_eq_of_lt inside.1 inside.2

/-- Consecutive rooted members at a shared date have consecutive actual
addresses, even across the zero and last-age seam. -/
theorem actual_step (x₀ : x ∈ Y) (ab : a ≤ b) (bt : b ≤ t) (m : member A x b)
    (link : Gap15.neighborsAt A x j b) (z : RimRoot A Y a b j (near A x j)) :
    (atCell A ⟨near A x j,b⟩).addr.val = (atCell A ⟨x,b⟩).addr.val + sign j := by
  rcases link.2.2.1 with ordinary|wrap
  · exact ordinary.2.1
  rw [←r.as_index p z.on.1 ab bt z.on.2,←r.as_index p x₀ ab bt m]
  exact wrap.1

end RepairInterval

namespace OldRow
variable (h : OldRow A o rim a) (r : RepairInterval A (rimSpace A o) a t) (p : Protocol f)
include h r p

/-- The entire line of current members has the origin of the original
surviving shoulder. No restriction on how long an unrelated grant lasts
is required. -/
theorem common_origin (ab : a ≤ b) (bt : b ≤ t) (z : RimRoot A (rimSpace A o) a b j x) :
    o + (atCell A ⟨x,b⟩).addr.val * A.M.B = x := by
  induction z with
  | @old x x₀ init m =>
    have id₀ := (r.initial x₀ init ab bt).fixed p.table
    change index (atCell A ⟨x,b⟩).toHead = index (atCell A ⟨x,a⟩).toHead at id₀
    rw [r.as_index p x₀ ab bt m,r.as_index p x₀ le_rfl (ab.trans bt) init] at id₀
    obtain ⟨i,k,eq⟩ := x₀
    subst x
    exact congrArg (fun w : ℤ => o + w * A.M.B) (id₀.trans (h.placed i k init))
  | @link x x₀ _ m link z ih =>
    rw [r.actual_step p x₀ ab bt m link z,add_mul] at ih
    cases j <;> simp [sign,Gap15.near,Ten.shift] at ih <;> linarith

/-- Every actually occupied address is correct throughout the entire
interval. This conclusion does not require absence of a return contact. -/
theorem aligned (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
    (life : LifeRules A p.kill) (iq : i < s.Q) (ab : a ≤ b) (bt : b ≤ t)
    (m : member A (baseAt A o i) b) : (row A o b i).addr.val = i := by
  obtain ⟨j,z⟩ := r.one_root p c cost life (x:=baseAt A o i) ⟨i,iq,rfl⟩ ab bt m
  have eq := h.common_origin r p ab bt z
  have width : 0 < (A.M.B:ℤ) := by exact_mod_cast A.M.width
  exact mul_right_cancel₀ width.ne' (add_left_cancel eq)

end OldRow

end
end Gacs.Paper.Seventeen
