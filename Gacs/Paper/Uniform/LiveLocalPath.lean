module

public import Gacs.Paper.Uniform.LiveLocalClear

/-! §18.5. Positions of the actual send and receive slices.
Number them in posting order and use sign-reflection only
in the proof. The stamp and its two local indices stay in
the machine's original coordinates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

def axis (k : Bool) (x : ℤ) := if k then x else -x

theorem axis_twice (k : Bool) (a : ℤ) : axis k (axis k a) = a := by
  cases k <;> simp [axis]

theorem ahead (k : Bool) (a : ℤ) : axis k (a+1) = axis k a + sign k := by
  cases k
  · change -(a+1) = -a + (-1);omega
  rfl

theorem behind (k : Bool) (a : ℤ) : axis k (a-1) = axis k a + sign (!k) := by
  cases k
  · change -(a-1) = -a + 1;omega
  change a-1 = a+(-1); omega

def piece (c : Copy) (d : ℕ) := if c.travel then c.length-1-d else d
def raw (w : Location) (k : ℕ) := w.start + k/w.place.w
def mark (c : Copy) (d : ℕ) : Stamp :=
  ⟨raw c.src (piece c d),raw c.dst (piece c d),0,false,false⟩
def src (c : Copy) (d : ℕ) := axis c.travel (mark c d).origin
def dst (c : Copy) (d : ℕ) := axis c.travel (mark c d).target

structure Extent (n Q : ℕ) (w : Location) : Prop where
  pos : 0 < w.place.w
  divides : w.place.w ∣ n
  fits : w.start + n / w.place.w ≤ Q

structure Direct (Q : ℕ) (c : Copy) : Prop where
  left : Extent c.length Q c.src
  right : Extent c.length Q c.dst
  narrow : c.src.place.w = 1 ∨ c.dst.place.w = 1
  apart : c.disjoint = true ∨ c.src.place.w = c.dst.place.w
  moving : c.src.start ≠ c.dst.start
  positive : 0 < c.length

theorem piece_lt (g : d₀ < c.length) : piece c d₀ < c.length := by
  unfold piece;split <;> omega

theorem piece_swap (g : d₀ < c.length) : piece c (piece c d₀) = d₀ := by
  cases e : c.travel <;> simp [piece,e];omega

theorem Extent.bounds (h : Extent n Q w) (g : d₀ < n) :
    w.start ≤ raw w d₀ ∧ raw w d₀ < w.start+n/w.place.w := by
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul h.pos).mpr
    (g.trans_eq (Nat.div_mul_cancel h.divides).symm)) _⟩

variable (h : Direct Q c) (g : d₀ < c.length)
include h g

theorem sourceRange :
    c.start (mark c d₀).origin = true ∧ (mark c d₀).origin < Q := by
  have b := h.left.bounds (piece_lt g)
  exact ⟨decide_eq_true b,b.2.trans_le h.left.fits⟩

theorem targetRange :
    c.finish (mark c d₀).target = true ∧ (mark c d₀).target < Q := by
  have b := h.right.bounds (piece_lt g)
  exact ⟨decide_eq_true b,b.2.trans_le h.right.fits⟩

theorem endpoints :
    0 ≤ axis c.travel (src c d₀) ∧ axis c.travel (src c d₀) < Q ∧
    0 ≤ axis c.travel (dst c d₀) ∧ axis c.travel (dst c d₀) < Q := by
  have := (sourceRange h g).2
  have := (targetRange h g).2
  rw [src,dst,axis_twice,axis_twice]
  omega

theorem goes : src c d₀ < dst c d₀ := by
  have a := h.left.bounds (piece_lt g)
  have b := h.right.bounds (piece_lt g)
  have u := h.moving
  change axis c.travel (raw c.src (piece c d₀)) < axis c.travel (raw c.dst (piece c d₀))
  rcases h.apart with w|w
  · have sep := of_decide_eq_true w
    unfold Copy.into Copy.out at sep
    unfold axis Copy.travel
    split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
  unfold raw axis
  rw [w]
  split_ifs <;> simp_all only [Copy.travel,decide_eq_true_eq] <;> omega

omit g in
theorem fits : c.length ≤ Q := by
  rcases h.narrow with e|e
  · have a := h.left.fits
    rw [e,Nat.div_one] at a
    omega
  have b := h.right.fits
  rw [e,Nat.div_one] at b
  omega

omit g in
theorem numbers (d : ℕ) :
    c.sourceIndex (mark c d) = piece c d % c.src.place.w ∧
      c.targetIndex (mark c d) = piece c d % c.dst.place.w := by
  rcases h.narrow with k|k <;> simp [Copy.sourceIndex,Copy.targetIndex,mark,raw,k,Nat.mod_one]

omit h g in
theorem made (d : ℕ) :
    c.make (mark c d).origin (piece c d % c.src.place.w) = mark c d := by
  simp [Copy.make,Copy.target,mark,raw,Nat.div_add_mod']

theorem unique (b : d₁ < c.length) (e : mark c d₀ = mark c d₁) : d₀ = d₁ := by
  have x := congrArg Stamp.origin e
  have y := congrArg Stamp.target e
  have f : piece c d₀ = piece c d₁ := by
    rcases h.narrow with l|l
    · simpa [mark,raw,l] using x
    simpa [mark,raw,l] using y
  rw [← piece_swap g,f,piece_swap b]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

