module

public import Gacs.Paper.S20.Origin

/-! Consumer F, 20.8. Use visible potential
creators for the actual two periods of
10.16(f), not three. Start with either
creator at the left endpoint. If killed
before finishing, the other must still
be available and cannot die in turn.
A winning rightward arm that crosses a
leftward attempt must actually deliver. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) (x : ℤ) (a : Time)

def offer (j : Bool) (t : Time) :=
  ∃ z, Ten.bid A.L A.Tr j (decoded r h (Ten.shift x j s.next.B) t) z

def touched (y : ℤ) :=
  ∃ v, a ≤ v ∧ v ≤ a+5*s.next.high ∧ standing r h y v

def victory (j : Bool) :=
  touched r h a x ∨
  (j = true ∧ ∃ y, x-2*(s.next.B:ℤ) < y ∧ y ≤ x-(s.next.B:ℤ) ∧
    touched r h a (y+s.next.B))

def contender (t : Time) (j : Bool) :=
  victory r h x a j ∨ ∃ v, t ≤ v ∧ v ≤ t+s.next.high ∧
    ∀ u, v ≤ u → u ≤ v+s.next.high → ¬offer r h x j u

def emptySides :=
  ∀ y, 0 < |y-x| → |y-x| < (s.next.B:ℤ) → ¬touched r h a y

def Play :=
  emptySides r h x a → ∀ t, a ≤ t → t ≤ a+s.next.high → ∀ j,
    offer r h x j t → contender r h x a t j

/-- Each winning base on either side
puts a body across the target. The
rightward winner is allowed a different
base in case of conflict. -/
theorem scored (g : emptySides r h x a) {j : Bool} (f : victory r h x a j) :
    touched r h a x := by
  rcases f with k|⟨_,y,b,c,d⟩
  · exact k
  by_cases k : y+s.next.B = x
  · rwa [k] at d
  exact (g _ (abs_pos.mpr (sub_ne_zero.mpr k)) (by rw [abs_lt]; omega) d).elim

/-- Death of the first creator forces
the other to succeed before a second
death can break the two-period promise.
This does not use a third period of
continuous potential. -/
theorem wins (g : emptySides r h x a) (k : Play r h x a)
    (c : ∀ t, a ≤ t → t ≤ a+2*s.next.high → ∃ j, offer r h x j t) :
    touched r h a x := by
  obtain ⟨i,p⟩ := c a le_rfl le_self_add
  rcases k g a le_rfl le_self_add i p with f|⟨u,l,b,n⟩
  · exact scored r h x a g f
  have e : u+s.next.high ≤ a+2*s.next.high := by
    rw [two_mul,← add_assoc]
    exact add_le_add_left b _
  obtain ⟨j,q⟩ := c u l (le_self_add.trans e)
  have m : i ≠ j := by
    rintro rfl
    exact n _ le_rfl le_self_add q
  rcases k g u l b j q with f|⟨v,v₀,v₁,n'⟩
  · exact scored r h x a g f
  obtain ⟨y,h'⟩ := c v (l.trans v₀) (v₁.trans e)
  have a' : y = i ∨ y = j := by cases i <;> cases j <;> cases y <;> simp_all
  rcases a' with rfl|rfl
  · exact (n _ v₀ v₁ h').elim
  exact (n' _ le_rfl le_self_add h').elim

/-- The two directional races suffice
for the upper no-birth prohibition. -/
theorem grows (d : discrete h) (k : Play r h x a) :
    ¬Ten.noBirth A.L A.Tr s.next.B (times s) (decoded r h) x a := by
  rintro ⟨_,m,⟨b₀,q₀⟩,b,_⟩
  have g : emptySides r h x a := by
    rintro y y₀ y₁ ⟨v,v₀,v₁,z⟩
    exact b v v₀ v₁ y y₀ y₁ ((covered r h d).mp z)
  obtain ⟨v,v₀,v₁,z⟩ := wins r h x a g k (fun t l k => ⟨b₀,q₀ t l (k.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 5) zero_le) _))⟩)
  exact m _ v₀ v₁ ((covered r h d).mp z)

/-- The upper tests two bodies around, throughout three periods. -/
def regionTests :=
  ∀ y, |y-x| ≤ 2*(s.next.B:ℤ) → ∀ b, a ≤ b → b ≤ a+3*s.next.high → guarded r h y b true

/-- The deployed test keeps one bidder throughout all five waits,
and starts after the first two periods. -/
def FixedPlay :=
  2*s.next.high ≤ a → regionTests r h x a → emptySides r h x a → ∀ j, (∀ t, a ≤ t → t ≤ a+5*s.next.high →
    offer r h x j t) → victory r h x a j

theorem grows_fixed (d : discrete h) (k : FixedPlay r h x a) :
    ¬Ten.noBirth A.L A.Tr s.next.B (times s) (decoded r h) x a := by
  rintro ⟨late,m,⟨j,c⟩,b,tests⟩
  have g : emptySides r h x a := by
    rintro y y₀ y₁ ⟨v,v₀,v₁,z⟩
    exact b v v₀ v₁ y y₀ y₁ ((covered r h d).mp z)
  obtain ⟨v,v₀,v₁,z⟩ := scored r h x a g (k late tests g j c)
  exact m _ v₀ v₁ ((covered r h d).mp z)

end
end Gacs.Paper.Twenty
