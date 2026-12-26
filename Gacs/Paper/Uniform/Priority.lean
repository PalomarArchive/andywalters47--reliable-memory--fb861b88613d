module

public import Gacs.Paper.Uniform.Line

/-! I → §9.6. Equivalence of the forward first-write mask and
Nine.pfor's right fold. The value of every operand, including
guard operands, comes from a single immutable old neighborhood. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple Word)
noncomputable section
variable {q : ℕ} {P : Rules} {F : Params} {r : Triple q}

def filled (P : Rules) (F : Params) (r : Triple q) (I : Instruction) :=
  enabled (specialize F I) r →
    Nine.width (specialize F I) r ≤ (rhs P F (specialize F I) r).length

def choose (x : Pair) (i : ℕ) (b : Bool) :=
  if x.1.testBit i then x.2.testBit i else b

theorem priorityBit (d : Plan) (x : Pair) (i : ℕ) (b : Bool) :
    choose (commit d x) i b = choose x i
      (if allowed d |>.testBit i then (d.2.2 <<< d.2.1.1).testBit i else b) := by
  unfold choose
  have h := commit_bit d x i
  refine (congrArg (fun u : Bool × Bool => if u.1 then u.2 else b) h).trans ?_
  rw [allowed_bit]
  simp only [runBit]
  cases x.1.testBit i <;>
    cases (d.1 && !decide (i < d.2.1.1) && decide (i < d.2.1.2)) <;> rfl

theorem fires (I : Instruction) (i : ℕ) :
    (allowed (plan P F r I)).testBit i = true ↔
      enabled (specialize F I) r ∧
      ((span (specialize F I).target r).first ≤ i ∧ i < (span (specialize F I).target r).past) := by
  rw [enabled_iff,allowed_bit]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    not_lt,and_assoc]
  rfl

/-- At one position, the earlier hardware write has exactly the
effect of applying Nine.command after all remaining rules. -/
theorem command_bit (I : Instruction) (h : filled P F r I) (x : Pair) (v : Word q) (i : Fin q) :
    choose (commit (plan P F r I) x) i.val (v i) =
      choose x i.val (command P F (specialize F I) r v i) := by
  rw [priorityBit]
  congr 1
  have l := fires (P := P) (F := F) (r := r) I i.val
  by_cases on : enabled (specialize F I) r
  case neg =>
    rw [ite_eq_right (fun h => on (l.mp h).1),disabled _ _ _ _ _ on]
  let a := (span (specialize F I).target r).first
  let b := (span (specialize F I).target r).past
  simp only [command,Nine.guard,on,ite_true,assign,put]
  by_cases u : a ≤ i.val ∧ i.val < b
  case neg => rw [ite_eq_right (fun h => u (l.mp h).2),ite_eq_right u]
  rw [ite_eq_left (l.mpr ⟨on,u⟩),ite_eq_left u]
  have g : i.val-a < Nine.width (specialize F I) r := by change i.val-a < b-a; omega
  have l := g.trans_le (h on)
  have k := result_bit P F I r (i.val-a) g
  rw [bitAt,List.getElem?_eq_getElem l] at k
  rw [Nat.testBit_shiftLeft,show (plan P F r I).2.1.1 = a by rfl,
    decide_eq_true u.1,Bool.true_and,k,List.getElem?_eq_getElem l]
  rfl

def applied (P : Rules) (F : Params) (r : Triple q) (ps : Rules) (x : Pair) :=
  ps.foldl (fun v I => commit (plan P F r I) v) x

theorem execution (ps : Rules) (e : ∀ I ∈ ps, filled P F r I) (x : Pair) (i : Fin q) :
    choose (applied P F r ps x) i.val (r.2.1 i) =
      choose x i.val (perform (pfor (ps.map (specialize F)) (command P F)) r i) := by
  induction ps generalizing x with
  | nil => rfl
  | cons I ps ih =>
    have l := ih (fun j d => e j (List.mem_cons_of_mem I d)) (commit (plan P F r I) x)
    rw [command_bit I (e I (by simp))] at l
    exact l

def answer (x : Pair) (base : ℕ) := fresh x.1 base ||| (x.1 &&& x.2)

theorem agreement (e : ∀ I ∈ P, filled P F r I) (i : Fin q) :
    (answer (applied P F r P (0,0)) (old r).2.1).testBit i.val =
      runRules P F r i := by
  have h := execution P e (0,0) i
  have k : ((old r).2.1).testBit i.val = r.2.1 i := by
    simp [old,bit_value,bitAt,i.isLt]
  rw [answer,Nat.testBit_or,Nat.testBit_and,fresh_bit,k]
  unfold choose at h
  simp only [Nat.zero_testBit,Bool.false_eq_true,ite_false] at h
  cases z : (applied P F r P (0,0)).1.testBit i.val <;>
    simp only [z,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
      Bool.false_or,Bool.or_false,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> exact h

end
end Gacs.Paper.Uniform.Reader
