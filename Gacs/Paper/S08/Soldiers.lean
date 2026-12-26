module

public import Gacs.Paper.S08.ACA
public import Mathlib.Data.ZMod.ValMinAbs

/-! Gács, Theorem 8.1 and Definition 8.10, pp. 77–78.
Keep the exact least-absolute-value remainder, including the
positive choice when the two representatives tie. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} {U : ℕ}

def amod (n : ZMod U) := n.valMinAbs

/-- Formula (8.5) including its strict lower and weak upper
endpoints, in doubled integer units. -/
theorem representative [NeZero U] (n : ZMod U) :
    - (U:ℤ) < amod n * 2 ∧ amod n * 2 ≤ U ∧ ((amod n : ℤ) : ZMod U) = n :=
  ⟨n.valMinAbs_mem_Ioc.1,n.valMinAbs_mem_Ioc.2,n.coe_valMinAbs⟩

/-- The zero remainder represents equal ages. -/
theorem amod_zero (U : ℕ) : amod (0 : ZMod U) = 0 := ZMod.valMinAbs_zero _

/-- A lead of one is seen as +1 at every permitted modulus. -/
theorem amod_one (size : 2 < U) : amod (1 : ZMod U) = 1 := by
  have : NeZero U := ⟨by omega⟩
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp,by simp; omega⟩

/-- A lag of one is seen as −1 at every permitted modulus. -/
theorem amod_neg_one (size : 2 < U) : amod (-1 : ZMod U) = -1 := by
  have : NeZero U := ⟨by omega⟩
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp,by simp; omega⟩

/-- Adding one changes the age even on a wrap. -/
theorem advance_ne (size : 2 < U) (a : ZMod U) : a+1 ≠ a := by
  intro e
  have z : (1 : ZMod U) = 0 := add_left_cancel (e.trans (add_zero _).symm)
  have l := amod_one size
  rw [z,amod_zero] at l
  contradiction

/-- For odd modulus, two ages each seeing the other as
non-lagging must agree. -/
theorem mutual_ages (odd : Odd U) {a b : ZMod U}
    (f : 0 ≤ amod (b-a)) (r : 0 ≤ amod (a-b)) : b = a := by
  have nonhalf : 2 * (b-a).val ≠ U := by
    obtain ⟨k,e⟩ := odd
    omega
  have e : amod (a-b) = -amod (b-a) := by
    rw [← neg_sub b a]
    exact ZMod.valMinAbs_neg_of_ne_half nonhalf
  rw [e] at r
  have z : amod (b-a) = 0 := by omega
  exact sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp z)

abbrev Cell (S : Type) (U : ℕ) := S × S × ZMod U

def Cur (s : Cell S U) := s.1
def Prev (s : Cell S U) := s.2.1
def Age (s : Cell S U) := s.2.2

def view (s n : Cell S U) := if Age n = Age s then Cur n else Prev n
def ahead (s n : Cell S U) := 0 ≤ amod (Age n - Age s)
def allowed (l s r : Cell S U) := ahead s l ∧ ahead s r

variable (Tr : Transition S)

def advance (l s r : Cell S U) : Cell S U :=
  (Tr (view s l,Cur s,view s r),Cur s,Age s + 1)

def march (Tr : Transition S) (U : ℕ) : Transition (Cell S U) :=
  fun (l,s,r) => if allowed l s r then advance Tr l s r else s

/-- Every permitted update changes the record by advancing
the age, even if the simulated state happens to stay fixed. -/
theorem advance_changes (size : 2 < U) (l s r : Cell S U) : advance Tr l s r ≠ s :=
  fun e => advance_ne size (Age s) (congrArg Age e)

/-- Freedom in 8.2 means exactly the two comparisons on p. 77. -/
theorem free_iff (size : 2 < U) (ξ : Config ℤ (Cell S U)) (x : ℤ) :
    x ∈ free (march Tr U) ξ ↔ allowed (ξ (x-1)) (ξ x) (ξ (x+1)) := by
  change (if allowed (ξ (x-1)) (ξ x) (ξ (x+1)) then advance Tr (ξ (x-1)) (ξ x) (ξ (x+1)) else ξ x) ≠ ξ x ↔ _
  split
  · exact iff_of_true (advance_changes Tr size _ _ _) (by assumption)
  · exact iff_of_false (fun e => e rfl) (by assumption)

/-- At any free position the transition uses precisely the
two views of its neighbors in the marching rule. -/
theorem free_advance (size : 2 < U) {ξ : Config ℤ (Cell S U)} {x : ℤ}
    (h : x ∈ free (march Tr U) ξ) :
    nextRow (march Tr U) ξ x = advance Tr (ξ (x-1)) (ξ x) (ξ (x+1)) :=
  ite_eq_left ((free_iff Tr size ξ x).mp h)

end
end Gacs.Paper.Eight
