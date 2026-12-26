module

public import Gacs.Paper.Uniform.CopyPay

/-! 18.5 → 19.8. Both orientations of a protected local
copy. Reflecting a real left transfer reverses column order
*and* within-cell slice order. Thus the received word agrees
at the actual, unreflected addresses in both directions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve
noncomputable section

/-- A physical interval of N mail-width slices in a track
carrying w such slices per address. -/
structure Place (Q N : ℕ) where
  start : ℕ
  w : ℕ
  pos : 0 < w
  divides : w ∣ N
  room : start + N/w ≤ Q

abbrev Track (α : Type) := ℕ → ℕ → α

namespace Place
variable {Q N : ℕ} (a : Place Q N) {α : Type}

def base (back : Bool) := if back then Q - a.start - N/a.w else a.start
def orient (back : Bool) (f : Track α) : Track α :=
  if back then fun x j => f (Q-1-x) (a.w-1-j) else f

def unpack (f : Track α) : Fin N → α := fun k => f (a.start+k.val/a.w) (k.val%a.w)

theorem space (back : Bool) : a.base back + N/a.w ≤ Q := by
  have := a.room
  unfold base; split <;> omega

private theorem mirror {k : ℕ} (v : k < N) :
    (N-1-k)/a.w = N/a.w-1-k/a.w ∧ (N-1-k)%a.w = a.w-1-k%a.w := by
  have p := Nat.mod_lt k a.pos
  have l : a.w-1-k%a.w < a.w := by omega
  have t := Nat.div_add_mod k a.w
  have p : k/a.w+1 ≤ N/a.w :=
    (Nat.div_lt_iff_lt_mul a.pos).mpr (v.trans_eq (Nat.div_mul_cancel a.divides).symm)
  have cap := Nat.mul_le_mul_left a.w p
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_div_cancel' a.divides] at cap
  have e : N-1-k = a.w*(N/a.w-1-k/a.w)+(a.w-1-k%a.w) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_div_cancel' a.divides]
    omega
  rw [e,Nat.mul_add_div a.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l]
  simp

def reverse (back : Bool) (k : Fin N) : ℕ := if back then N-1-k.val else k.val

theorem reverse_lt (back : Bool) (k : Fin N) : reverse back k < N := by
  unfold reverse; split <;> omega

theorem reflect (back : Bool) (f : Track α) (k : Fin N) :
    a.orient back f (a.base back + reverse back k/a.w) (reverse back k%a.w) = a.unpack f k := by
  cases back
  · rfl
  have p : k.val/a.w < N/a.w :=
    (Nat.div_lt_iff_lt_mul a.pos).mpr (k.isLt.trans_eq (Nat.div_mul_cancel a.divides).symm)
  have t := Nat.mod_lt k.val a.pos
  have m := a.room
  have h := a.mirror k.isLt
  simp only [reverse,orient,base,unpack,↓reduceIte,h.1,h.2]
  have reflected (i n j : ℕ) (e : i < n) (b : j+n ≤ Q) :
      Q-1-(Q-j-n + (n-1-i)) = j+i := by
    rw [Nat.sub_sub]
    apply Nat.sub_eq_of_eq_add
    have k := Nat.sub_add_cancel b
    have y := Nat.sub_add_cancel (show 1+i ≤ n by omega)
    rw [Nat.sub_sub Q j,Nat.sub_sub n 1]
    exact (by linarith only [k,y])
  rw [reflected _ _ _ p m]
  congr 1; omega

end Place

/-- Oriented direct copy. When widths differ the intervals
are disjoint. With equal width a simple shift may overlap. -/
structure Leg {Q N : ℕ} (a b : Place Q N) where
  back : Bool
  single : a.w = 1 ∨ b.w = 1
  forward : a.base back + N/a.w ≤ b.base back ∨
    (a.w=b.w ∧ a.base back ≤ b.base back)

namespace Leg
variable {Q N : ℕ} {a b : Place Q N}

def path (c : Leg a b) : Path Q :=
  ⟨a.base c.back,b.base c.back,a.w,b.w,N,a.pos,b.pos,c.single,a.divides,b.divides,
    a.space c.back,b.space c.back,c.forward⟩

variable {s : Level} {u v : Place s.Q N} (c : Leg u v) {α : Type}
  (l : Log α) (before after : Track α)

/-- Bind both ends of the actual mail trace to the two
tracks and keep the local service inputs separate. -/
def protectedCopy : Prop :=
  l.old = u.orient c.back before ∧ l.last = v.orient c.back after ∧
  c.path.service l ∧ c.path.latch l ∧ l.start + c.path.cost*s.low ≤ l.finish

theorem exact_word (h : c.protectedCopy l before after) :
    v.unpack after = u.unpack before := by
  obtain ⟨p,q,m,r,t⟩ := h
  funext k
  have z := c.path.copied l m r t _ (Place.reverse_lt c.back k)
  rw [← u.reflect c.back,← v.reflect c.back,← p,← q]
  exact z

end Leg
end
end Gacs.Paper.Uniform.Fabric
