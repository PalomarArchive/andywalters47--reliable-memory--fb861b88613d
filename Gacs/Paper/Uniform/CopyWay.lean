module

public import Gacs.Paper.Uniform.CopySide

/-! §§18.5 and 19.8–11. Use one local copy when the
intervals allow it and the p.177 two-copy reduction otherwise.
The temporary narrow window is inside the same colony and
the two legs have the correct common physical word. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve
noncomputable section

variable {Q N : ℕ} (a b : Place Q N)

/-- A direct transfer, or two through a narrow temporary. -/
inductive Way where
  | direct (c : Leg a b)
  | via (m : Place Q N) (d : Leg a m) (e : Leg m b)

namespace Place

def apart := a.start + N/a.w ≤ b.start ∨ b.start + N/b.w ≤ a.start

def direct (h : a.w = 1 ∨ b.w = 1) (e : a.apart b ∨ a.w = b.w) : Leg a b :=
  if f : a.start ≤ b.start then
    ⟨false,h,by
      simp only [base,Bool.false_eq_true,↓reduceIte]
      rcases e with (t|t)|t
      · exact Or.inl t
      · by_cases g : N = 0
        · simp [g,f]
        have q : 0 < N/b.w := Nat.div_pos (Nat.le_of_dvd (by omega) b.divides) b.pos
        omega
      exact Or.inr ⟨t,f⟩⟩
  else
    ⟨true,h,by
      simp only [base,↓reduceIte]
      have u := a.room
      have v := b.room
      rcases e with (t|t)|t
      · exact (f ((Nat.le_add_right _ _).trans t)).elim
      · left
        rw [Nat.sub_add_cancel (by omega : N/a.w ≤ Q-a.start),Nat.sub_sub]
        exact Nat.sub_le_sub_left t _
      right
      refine ⟨t,?_⟩
      rw [t]; omega⟩

/-- If an interval meets the first N columns, its period of
occupation ends no later than column 2N. Hence the last N
columns supply a disjoint location on the temporary track. -/
def spare (room : 3*N ≤ Q) : Place Q N :=
  ⟨if N ≤ a.start then 0 else Q-N,1,by decide,one_dvd _,by
    rw [Nat.div_one]; split <;> omega⟩

theorem safe (room : 3*N ≤ Q) : a.apart (a.spare room) := by
  have h := Nat.div_le_self N a.w
  simp only [apart,spare,Nat.div_one]
  split <;> omega

def way (h : a.w = 1 ∨ b.w = 1) (room : 3*N ≤ Q) : Way a b := by
  exact if e : a.start + N/a.w ≤ b.start ∨ b.start + N/b.w ≤ a.start ∨ a.w = b.w
    then .direct (a.direct b h (by unfold apart; tauto))
    else if f : a.w = 1 then
      .via (b.spare room) (a.direct _ (Or.inl f) (Or.inr f))
        ((b.spare room).direct b (Or.inl rfl)
          (Or.inl (Or.symm (b.safe room))))
    else
      .via (a.spare room) (a.direct _ (Or.inr rfl) (Or.inl (a.safe room)))
        ((a.spare room).direct b (Or.inl rfl) (Or.inr (h.resolve_left f).symm))

end Place

namespace Way
variable {s : Level} {u v : Place s.Q N} {α : Type} (c : Way u v)
  (before after : Track α)

def guarded : Prop :=
  match c with
  | .direct f => ∃ l, f.protectedCopy l before after
  | .via _ f g => ∃ l r t, f.protectedCopy l before t ∧ g.protectedCopy r t after ∧
      l.finish ≤ r.start

theorem copy (h : c.guarded before after) : v.unpack after = u.unpack before := by
  cases c with
  | direct f =>
    obtain ⟨l,e⟩ := h
    exact f.exact_word l _ _ e
  | via _ f g =>
    obtain ⟨l,r,t,e,k,_⟩ := h
    exact (g.exact_word r _ _ k).trans (f.exact_word l _ _ e)

/-- One clearing step before each leg. -/
def cost :=
  match c with
  | .direct f => 1 + f.path.cost
  | .via _ f g => (1 + f.path.cost) + (1 + g.path.cost)

theorem charged : c.cost ≤ 20*s.Q := by
  have h := (stages s).1
  cases c with
  | direct f =>
    have := f.path.bill
    simp only [cost]; omega
  | via _ f g =>
    have := f.path.bill
    have := g.path.bill
    simp only [cost]; omega

end Way
end
end Gacs.Paper.Uniform.Fabric
