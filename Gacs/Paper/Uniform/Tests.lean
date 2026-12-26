module

public import Gacs.Paper.Uniform.Guard

/-! I → §9.6. Read every inequality, including disabled rules'
remaining tests, so the cursor for the next field is correct. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {q m : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

def combine : Process (Bool × Bool) Bool := wire (fun w => w.1 && w.2)
def compareAll := each (update guard combine)
def tests := starting compareAll true

def all (t : List Inequality) (F : Params) (r : Triple q) :=
  t.all (fun a => passes a F r)

def comparisons (m : ℕ) (t : List Inequality) :=
  (t.map (fun a => guardCost m a + 9)).sum + 4

theorem test_loop (t : List Inequality) (h : Room m F r)
    (e : ∀ u ∈ t, validGuard m F r u) (x : Bool) :
    Acts compareAll m p (context P F r) (writeMany inequality t)
      (comparisons m t) x (all t F r && x) := by
  induction t generalizing x with
  | nil => rw [show (all [] F r && x) = x by simp [all]]; exact stop _ _
  | cons a t ih =>
    have d := guard_run (P := P) (p := p) a h (e a (by simp))
    have u : combine.Run m p (passes a F r,x) 1 (passes a F r && x) false :=
      wires _ _ (fun _ => rfl)
    have l := ih (fun y g => e y (List.mem_cons_of_mem a g)) (passes a F r && x)
    have k := (d.update u).more l
    have eq : (all t F r && (passes a F r && x)) = (all (a::t) F r && x) := by
      simp only [all,List.all_cons]; ac_rfl
    rw [eq] at k
    apply k.bound
    simp only [comparisons,List.map_cons,List.sum_cons]; omega

theorem tests_run (t : List Inequality) (h : Room m F r)
    (e : ∀ u ∈ t, validGuard m F r u) :
    Reads tests m p (context P F r) ((many inequality).write t)
      (comparisons m t) (all t F r) := by
  have a := (test_loop (P := P) (p := p) t h e true).start true (fun _ => rfl)
  rw [Bool.and_true] at a
  exact a

/-- The branch bit is equivalent to the exact guard used by
Nine.command, with endpoint specialization first. -/
theorem enabled_iff (I : Instruction) (F : Params) (r : Triple q) :
    enabled (specialize F I) r ↔ all I.tests F r = true := by
  change (∀ a ∈ I.tests.map (resolved F), holds r a) ↔ _
  rw [List.forall_mem_map]
  simp only [all,List.all_eq_true,passes,decide_eq_true_eq,exact_test]

end
end Gacs.Paper.Uniform.Reader
