module

public import Gacs.Paper.Uniform.Each

/-! I → §9.6. Signed coefficients in a comparison are read in
their literal sign-magnitude encoding. Two registers keep the
positive and negative totals. Only the final unsigned comparison
needs to inspect the high-end bound on these totals. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {q m n : ℕ} {p a : Bits} {P : Rules} {F : Params} {r : Triple q}
  {c : Context} {x : ℕ}

theorem literal (x : ℕ) (p : Bits) (c : Context) :
    Reads getNumber m p c (number.write x) (20*m+9) x := by
  intro t e
  have h := natural (m := m) x p c t e
  rw [List.length_append,number_size] at e
  exact h.bound (by omega)

theorem literal_fit (x : ℕ) (h : (number.write x).length ≤ m) : x < 2^m := by
  rw [number_size] at h
  exact (Nat.lt_log2_self (n := x)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

abbrev Pair := ℕ × ℕ

def halves (b : Bool) (u : ℕ) : Pair := if b then (0,u) else (u,0)

def signed (f : Reader ℕ) : Reader Pair :=
  option (map f (fun u => (false,u))) (map f (fun u => (u,false)))

theorem Reads.signed {f : Reader ℕ} (h : Reads f m p c a n x) (b : Bool) :
    Reads (Reader.signed f) m p c (b::a) (2+n) (halves b x) := by
  cases b
  · apply Reads.left
    apply h.map
    intro i; change (_,false) = (_,Nat.testBit 0 i); rw [Nat.zero_testBit]; rfl
  apply Reads.right
  apply h.map
  intro i; change (false,_) = (Nat.testBit 0 i,_); rw [Nat.zero_testBit]; rfl

def split (a : ℤ) (x : ℕ := 1) := halves (decide (a < 0)) (a.natAbs*x)

theorem difference (a : ℤ) (x : ℕ) :
    ((split a x).1:ℤ) - ((split a x).2:ℤ) = a*x := by
  by_cases e : a < 0
  · have h : (a.natAbs:ℤ) = -a := by omega
    simp [split,halves,e,h]
  have h := Int.natAbs_of_nonneg (le_of_not_gt e)
  simp [split,halves,e,h]

def threshold := signed getNumber

theorem threshold_run (a : ℤ) :
    Reads threshold m p c (integer.write a) (20*m+11) (split a) := by
  have r := (literal (m := m) a.natAbs p c).signed (decide (a<0))
  unfold split; rw [mul_one]
  exact r.bound (by omega)

abbrev Term := ℤ × Source

def unsigned := usingValue (sequence getNumber field) Process.times

theorem unsigned_run (d : ℕ) (s : Source) (h : Room m F r) (e : fitsSlice m F r s.field) :
    Reads unsigned m p (context P F r) (number.write d ++ fieldArg.write s)
      (182*m+214) (d*asNat (source r (operand F s))) := by
  intro t l
  have j : d < 2^m := literal_fit d (by rw [List.length_append,List.length_append] at l; omega)
  have k := ((literal (m := m) d p (context P F r)).seq (field_run s h e)).use
    (times_run _ _ j)
  exact (k t l).bound (by omega)

def monomial := signed unsigned
def product (F : Params) (r : Triple q) (u : Term) :=
  split u.1 (asNat (source r (operand F u.2)))

theorem monomial_run (u : Term) (h : Room m F r) (e : fitsSlice m F r u.2.field) :
    Reads monomial m p (context P F r) ((pair integer fieldArg).write u)
      (182*m+216) (product F r u) := by
  have t := (unsigned_run (P := P) (p := p) u.1.natAbs u.2 h e).signed (decide (u.1<0))
  change Reads monomial m p (context P F r)
    (((decide (u.1<0))::number.write u.1.natAbs) ++ fieldArg.write u.2) _ _
  rw [List.cons_append]
  exact t.bound (by omega)

/-- Addition of both counters leaves the result exact modulo
the available width. The summands need not be compared. -/
def addPairs : Process (Pair × Pair) Pair :=
  (plus.fromPort (A := Pair × Pair) (fun z : Col Pair × Col Pair => (z.1.1,z.2.1))).zip
    (plus.fromPort (A := Pair × Pair) (fun z : Col Pair × Col Pair => (z.1.2,z.2.2)))

def total (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)

theorem add_pairs (x y : Pair) :
    addPairs.Run m p (x,y) 3 (total x y) (carry x.2 y.2 m) := by
  unfold addPairs
  exact ((plus_run x.1 y.1).fromPort _ (fun _ => rfl)).zip
    ((plus_run x.2 y.2).fromPort _ (fun _ => rfl))

end
end Gacs.Paper.Uniform.Reader
