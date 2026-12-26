module

public import Gacs.Paper.Uniform.Signed

/-! I → §9.6. Each elementary guard is the signed inequality
written in the instruction, evaluated on the old triple. The
high-end restriction is on the two final unsigned totals. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {q m : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

def addTerm := update monomial addPairs

def totals (F : Params) (r : Triple q) : List Term → Pair
  | [] => (0,0)
  | a :: t => total (product F r a) (totals F r t)

theorem totals_run (t : List Term) (h : Room m F r)
    (e : ∀ u ∈ t, fitsSlice m F r u.2.field) (x : Pair) :
    Acts (each addTerm) m p (context P F r) (writeMany (pair integer fieldArg) t)
      (t.length*(182*m+227)+4) x (total (totals F r t) x) := by
  induction t generalizing x with
  | nil =>
    have eq : total (totals F r []) x = x := by simp [total,totals]
    rw [eq,List.length_nil,zero_mul,zero_add]; exact stop addTerm x
  | cons a t ih =>
    have d := monomial_run (P := P) (p := p) a h (e a (by simp))
    have l := d.update (add_pairs _ x)
    have f := ih (fun u g => e u (List.mem_cons_of_mem a g)) (total (product F r a) x)
    have u := l.more f
    have eq : total (totals F r t) (total (product F r a) x) =
        total (totals F r (a::t)) x := by
      simp only [totals,total,Prod.mk.injEq]; constructor <;> omega
    rw [eq] at u
    rw [List.length_cons,Nat.succ_mul]
    exact u.bound (by omega)

def linear := starting (each addTerm) (false,false)

theorem linear_run (t : List Term) (h : Room m F r)
    (e : ∀ u ∈ t, fitsSlice m F r u.2.field) :
    Reads linear m p (context P F r) ((many (pair integer fieldArg)).write t)
      (t.length*(182*m+227)+4) (totals F r t) := by
  have u := totals_run (P := P) (p := p) t h e (0,0)
  exact u.start (false,false) (by
    intro i; change (false,false) = (Nat.testBit 0 i,Nat.testBit 0 i); simp)

def bound (a : Inequality) (F : Params) (r : Triple q) : Pair :=
  let x := totals F r a.1
  let y := split a.2
  (x.2+y.1,x.1+y.2)

def resolved (F : Params) (a : Inequality) : Inequality :=
  (a.1.map (fun t => (t.1,operand F t.2)),a.2)

theorem net (F : Params) (r : Triple q) (t : List Term) :
    ((totals F r t).1:ℤ) - ((totals F r t).2:ℤ) =
      (t.map fun u => u.1 * (asNat (source r (operand F u.2)) : ℤ)).sum := by
  induction t with
  | nil => simp [totals]
  | cons u t ih =>
    rw [List.map_cons,List.sum_cons,← ih,totals,total,product]
    have e := difference u.1 (asNat (source r (operand F u.2)))
    dsimp only
    omega

theorem exact_test (a : Inequality) (F : Params) (r : Triple q) :
    holds r (resolved F a) ↔ (bound a F r).2 ≤ (bound a F r).1 := by
  have t := net F r a.1
  have u := difference a.2 1
  rw [Nat.cast_one,mul_one] at u
  simp only [holds,resolved,List.map_map,Function.comp_def,bound]
  rw [← t]
  omega

def ge : Process Pair Bool :=
  less.branch (wire (fun _ => false)) (wire (fun _ => true))

theorem ge_run (x : Pair) (e : x.1 < 2^m) (d : x.2 < 2^m) :
    ge.Run m p x 3 (decide (x.2 ≤ x.1)) false := by
  have h := less_run (p := p) _ _ e d
  by_cases u : x.1 < x.2
  · rw [decide_eq_true u] at h
    rw [decide_eq_false (not_le_of_gt u)]
    exact h.yes (wires _ _ (fun _ => rfl)) _
  rw [decide_eq_false u] at h
  rw [decide_eq_true (le_of_not_gt u)]
  exact h.no (wires _ _ (fun _ => rfl)) _

def bothSides : Process (Pair × Pair) Pair :=
  addPairs.fromPort (fun z => ((z.1.2,z.1.1),z.2))

def guard := usingValue (sequence linear threshold) (bothSides.seq ge)

def validGuard (m : ℕ) (F : Params) (r : Triple q) (a : Inequality) :=
  (∀ u ∈ a.1, fitsSlice m F r u.2.field) ∧
  (bound a F r).1 < 2^m ∧ (bound a F r).2 < 2^m

def guardCost (m : ℕ) (a : Inequality) :=
  a.1.length*(182*m+227)+20*m+24

def passes (a : Inequality) (F : Params) (r : Triple q) :=
  decide ((bound a F r).2 ≤ (bound a F r).1)

theorem guard_run (a : Inequality) (h : Room m F r) (e : validGuard m F r a) :
    Reads guard m p (context P F r) (inequality.write a) (guardCost m a)
      (passes a F r) := by
  let x := totals F r a.1
  let y := split a.2
  have b : bothSides.Run m p (x,y) 3 (bound a F r) (carry x.1 y.2 m) :=
    (add_pairs (x.2,x.1) y).fromPort _ (fun _ => rfl)
  have z := (linear_run (p := p) (P := P) a.1 h e.1).seq (threshold_run a.2)
  have u := z.use (b.seq (ge_run _ e.2.1 e.2.2))
  exact u.bound (by unfold guardCost; omega)

end
end Gacs.Paper.Uniform.Reader
