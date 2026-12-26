module

public import Gacs.Paper.Uniform.BootLegal

/-! I → 19.5. Exact semantics of the four parallel leading
writes on every old input. Param 0 sees the full serialized
list, including the requesting instruction itself. Every
expression in the body still reads the very same old triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable (w : Rows) (x : Sample)

def out := runRules (rules w) x.F x.triple
def reply := Nine.bitAt (Nine.rules.write (rules w)) (cursor x - (1 + p (length w)))

def posted (v : Word x.q) :=
  let a := Rows.fill v (mark x 3) (mark x 2) (ordinal x)
  let b := Rows.fill a (mark x 2) (mark x 1) (p (length w))
  let c := Rows.fill b (mark x 1) (mark x 0) (length w)
  put c (mark x 0) x.trailer [reply w x]

private theorem body (P : Rules) :
    pfor (w.code.map (specialize x.F)) (command P x.F) x.triple x.triple.2.1 = w.out x := by
  rw [w.exact_out x]
  simp only [Rows.code,List.map_cons,List.map_nil,pfor_cons,above,effect]
  rfl

private theorem disabled (h : ¬ live x) (t : Slice) (o : Operation) (a : List Source)
    (v : Word x.q) :
    command (rules w) x.F (specialize x.F ⟨guard,t,o,a⟩) x.triple v = v :=
  Nine.disabled _ _ _ _ _ (mt (enabled x t o a).mp h)

private theorem writes (h : live x) {i j : Sample → ℕ} (l : Place i) (r : Place j)
    (o : Operation) (a : List Source) (v : Word x.q) :
    command (rules w) x.F (specialize x.F ⟨guard,area l r,o,a⟩) x.triple v =
      put v (i x) (j x) (calculate (rules w) x.F (j x - i x)
        (a.map (fun v => Nine.source x.triple (operand x.F v))) x.triple o) := by
  rw [command,Nine.guard,ite_eq_left ((enabled x _ _ _).mpr h)]
  simp only [assign,rhs,Nine.width,span,specialize,located,Nine.index,List.map_map,Function.comp_def]

theorem executed :
    out w x = if live x then posted w x (w.out x) else w.out x := by
  change perform (pfor ((make w (length w)).map (specialize x.F))
    (command (rules w) x.F)) x.triple = _
  simp only [perform,make,List.map_cons,pfor_cons,above,body,answer,measure,prefixLen,register]
  by_cases h : live x
  · rw [ite_eq_left h,writes w x h,writes w x h,writes w x h,writes w x h]
    simp only [calculate,Expr.computed,addr.correct,List.map_cons,List.map_nil,
      Nine.parameter,operand,located,Nine.source,span,Nine.index]
    rfl
  rw [ite_eq_right h,disabled w x h,disabled w x h,disabled w x h,disabled w x h]

end
end Gacs.Paper.Uniform.Template.Boot
