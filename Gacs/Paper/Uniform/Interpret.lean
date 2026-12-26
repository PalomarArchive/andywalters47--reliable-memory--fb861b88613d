module

public import Gacs.Paper.Uniform.Priority

/-! I → F, Theorem 9.2 at the actual Nine.computes interface.
The graph below is independent of the rule template, parameters,
level, width and data. Its startup prefix stores the binary length
of My-rules. The hypotheses constrain register widths and actual
pass costs, with no witness of correctness or execution supplied. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Process Reader
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

namespace Reader

def lines (m : ℕ) (ps : Rules) := (ps.map (fun I => lineCost m I + 5)).sum + 4

theorem lines_run (ps : Rules) (h : Room m F r) (e : ∀ I ∈ ps, Allowed m F r I)
    (l : (rules.write P).length ≤ m) (x : Pair) :
    Acts (each applyLine) m p (context P F r) (rules.write ps) (lines m ps) x
      (applied P F r ps x) := by
  induction ps generalizing x with
  | nil => exact stop _ _
  | cons I ps ih =>
    have u := line_run (p := p) I h (e I (by simp)) l x
    have v := ih (fun j d => e j (List.mem_cons_of_mem I d)) (commit (plan P F r I) x)
    exact (u.more v).bound (by simp only [lines,List.map_cons,List.sum_cons]; omega)

end Reader

/-- Copy the program cursor from the literal original and clear
the two commit registers. The output on unwritten columns is
the old center. No auxiliary cells outside the strip are used. -/
def interpreter : Process Unit ℕ :=
  let begin : Process Unit (State Pair) := load.port (fun u => ((u.1,u),false,false))
  (begin.seq (each applyLine)).port
    (fun z => (!z.2.1 && z.1.2.2.2.2.1) || (z.2.1 && z.2.2))

def rounds (P : Rules) (m : ℕ) := 48*m+61+lines m P

theorem processor (P : Rules) (H : Params) (r : Triple q)
    (e : (initial P (digits q :: H) r).length ≤ m)
    (h : ∀ I ∈ P, Allowed m (digits q :: H) r I) :
    let F := digits q :: H
    interpreter.Run m (initial P F r) () (rounds P m)
      (answer (applied P F r P (0,0)) (old r).2.1) false := by
  intro F
  have l := load_run P H r e
  have u := l.port (C := State Pair) (fun v => ((v.1,v),false,false))
    (z := ((asNat (rules.write P),context P F r),0,0))
    (by intro i
        change (_,false,false) = (_,Nat.testBit 0 i,Nat.testBit 0 i)
        rw [Nat.zero_testBit]; rfl)
  have d : initial P F r = startText P ++ (rules.write P ++ sourceWords F r) :=
    congrArg (startText P ++ ·) (List.append_assoc ..)
  change (initial P F r).length ≤ m at e
  rw [d,List.length_append,List.length_append] at e
  have width : q ≤ m := by
    rw [sourceWords,List.length_append,inputsOf,List.length_append,List.length_append,
      List.length_ofFn,List.length_ofFn,List.length_ofFn] at e
    omega
  have room : Room m F r := ⟨width,by omega⟩
  have t := lines_run (p := initial P F r) (P := P) P room h (by omega) (0,0) []
    (by rw [List.append_nil]; omega)
  rw [List.append_nil] at t
  apply (u.seq t).port
  intro i
  exact (show (answer (applied P F r P (0,0)) (old r).2.1).testBit i =
    ((!(applied P F r P (0,0)).1.testBit i && (old r).2.1.testBit i) ||
    ((applied P F r P (0,0)).1.testBit i && (applied P F r P (0,0)).2.testBit i))
      from by rw [answer,Nat.testBit_or,fresh_bit,Nat.testBit_and]).symm

/-- A single finite nearest-neighbor work rule. -/
def device := (interpreter.code.device (interpreter.send ()) interpreter.get).machine

def steps (P : Rules) (m : ℕ) := 1+2*(rounds P m+1)*m

/-- The numerical conditions are on the actual bits of the
program. The writing hypotheses say that an enabled assignment
fills its target. Short copies and multi-bit Param targets would
require a different write mask. -/
theorem computes (P : Rules) (H : Params) (q m c : ℕ)
    (init : (startText P).length + (text P (digits q :: H)).length + 3*q ≤ m)
    (space : m+1 ≤ workSpace c (text P (digits q :: H)).length q)
    (time : steps P m ≤ workTime c (text P (digits q :: H)).length q)
    (fits : ∀ (r : Triple q) I, I ∈ P → Allowed m (digits q :: H) r I)
    (writes : ∀ (r : Triple q) I, I ∈ P → filled P (digits q :: H) r I) :
    Nine.computes device (startText P) P (digits q :: H) q c (m+1) 1 := by
  let F := digits q :: H
  have pos : 0 < m := by rw [text_length,rules_length] at init; omega
  apply Flow.compiled interpreter.code (interpreter.send ()) interpreter.get
    _ _ _ _ _ m space init pos
  intro r
  have e : (initial P F r).length ≤ m := by
    have l := input_length (startText P) P F r
    rw [inputText,letters,List.length_map] at l
    exact l.le.trans init
  obtain ⟨t,v,k,h,d⟩ := processor P H r e (fits r)
  refine ⟨t,v,false,h,fun i => (d i.val).trans (agreement (writes r) i),?_⟩
  exact le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 (Nat.succ_le_succ k))) 1) time

end
end Gacs.Paper.Uniform
