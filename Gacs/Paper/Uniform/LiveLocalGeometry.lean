module

public import Gacs.Paper.Uniform.LiveLocalIndex

/-! §18.5. Forward coordinates, terminal and initial
post tests, and repeated destinations in a wider receiver. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

def here (Q : ℕ) (c : Copy) (x : ℤ) :=
  0 ≤ axis c.travel x ∧ axis c.travel x < Q

def loc (c : Copy) (x : ℤ) := (axis c.travel x).toNat

theorem plain (a : here Q c i) : axis c.travel (loc c i) = i := by
  unfold loc
  rw [Int.toNat_of_nonneg a.1,axis_twice]

theorem between (h : Direct Q c) (g : d₀ < c.length)
    (a : src c d₀ ≤ i) (b : i ≤ dst c d₀) : here Q c i := by
  have p := endpoints h g
  unfold here axis at *
  cases f : c.travel <;> simp [f] at * <;> omega

theorem indexed (c : Copy) (d : ℕ) :
    (mark c d₀).origin = d ↔ src c d₀ = axis c.travel d := by
  constructor
  · exact fun e => congrArg _ (congrArg Int.ofNat e)
  intro e
  rw [← sourceAddress,e,axis_twice]
  rfl

theorem topIndex (h : Direct Q c) (x : ℕ) (p : ℕ) (g : p < c.src.place.w) :
    c.sourceIndex (c.make x p) = p := by
  rcases h.narrow with a|a
  · rw [a] at g
    simp [Copy.sourceIndex,a,Nat.mod_one,show p=0 by omega]
  simp only [Copy.sourceIndex,Copy.make,Copy.target,a,Nat.div_one,Nat.add_sub_cancel_left]
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt g]

theorem bottomIndex (h : Direct Q c) (x : ℕ) :
    c.sourceIndex (c.make x c.bottom) = c.bottom := by
  apply topIndex h
  have := h.left.pos
  unfold Copy.bottom;split <;> omega

theorem lead (h : Direct Q c) (j : here Q c i) (start : c.start (loc c i) = true) :
    i ≤ src c 0 ∧ (c.first (loc c i) = true ↔ i = src c 0) := by
  have f := (first h).1
  have q := plain j
  have z := of_decide_eq_true start
  unfold Copy.first at f ⊢
  rw [beq_iff_eq] at f ⊢
  rw [← f]
  unfold src axis at *
  cases u : c.travel <;> simp [u] at * <;> omega

theorem noLast (h : Direct Q c) (g : d₀ < c.length) (j : here Q c i)
    (start : c.start (loc c i) = true) (b : src c d₀ < i) :
    c.back (loc c i) = false := by
  have f := of_decide_eq_true (sourceRange h g).1
  have q := plain j
  have z := of_decide_eq_true start
  unfold Copy.back
  rw [Bool.eq_false_iff];intro u₀;rw [beq_iff_eq] at u₀
  unfold src axis at *
  cases u : c.travel <;> simp [u] at * <;> omega

theorem repeated (h : Direct Q c) (g : d₀+1 < c.length)
    (e : dst c (d₀+1) = dst c d₀) : c.disjoint = true := by
  rcases h.apart with a|a
  · exact a
  have w : c.dst.place.w = 1 := h.narrow.elim (fun v => a ▸ v) id
  have y := congrArg (axis c.travel) e
  simp only [dst,axis_twice,Int.ofNat_inj,mark,raw,w,Nat.div_one,Nat.add_right_inj] at y
  have q := congrArg (piece c) y
  rw [piece_swap g,piece_swap (by omega : d₀ < c.length)] at q
  omega

theorem beyond (h : Direct Q c) (g : d₀ < c.length) (e : c.disjoint = true)
    (j : here Q c i) (w : dst c d₀ ≤ i) : c.start (loc c i) = false := by
  have p := plain j
  have v := of_decide_eq_true (targetRange h g).1
  have sep := of_decide_eq_true e
  have a := of_decide_eq_true (sourceRange h g).1
  unfold Copy.start
  rw [decide_eq_false_iff_not]
  unfold dst axis Copy.travel at w
  unfold axis Copy.travel at p
  split_ifs at w p <;> simp_all only [decide_eq_true_eq] <;> omega

theorem frontOrder (h : Direct Q c) (g : d₀ < c.length) : src c d₀ ≤ src c 0 := by
  induction d₀ with
  | zero => exact le_rfl
  | succ d ih => exact (adjacent h g).1.1.trans (ih (by omega))

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

