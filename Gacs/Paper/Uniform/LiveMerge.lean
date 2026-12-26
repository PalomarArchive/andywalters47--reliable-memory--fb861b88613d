module

public import Gacs.Paper.Uniform.LiveCarried

/-! I → F. Jobs from a reserved code window are concurrent
with ordinary updates. The two banks have distinct job rows.
A payload job never has an implicit narrow effect. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

variable {m d : ℕ} {v u : Sample → Orders}

namespace Wiring

def merge (x : Wiring m (d+1) u) (y : Wiring m (d+1) v) :
    Wiring m (d+9) (fun t => Live.merge (u t) (v t)) := by
  refine ⟨x.put.widen (by omega),x.get.widen (by omega),?_,?_⟩
  · intro i
    let idle := ((y.act i).code.eq (Form.const 0))
    let keep := Link.choose idle ((x.move i).widen (by omega)) (Link.fixed (none,0))
    exact (Link.choose ((Flag.yes (y.move i).peer).widen (by omega))
      ((y.move i).widen (by omega)) keep).rename (by
        intro t
        simp only [Live.merge]
        cases (v t).move i <;> cases (v t).action i <;> try rfl
        rename_i b
        cases b <;> rfl)
  intro i
  let idle := ((y.act i).code.eq (Form.const 0))
  let op := Operation.choose idle ((x.act i).widen (by omega)) ((y.act i).widen (by omega))
  exact (op.widen (by omega)).rename (by
    intro t _
    simp only [Live.merge]
    cases (v t).action i <;> try rfl
    rename_i b
    cases b <;> rfl)

def mirror (x : Wiring m (d+1) u) : Wiring m (d+1) (fun t => Live.mirror (u t)) :=
  ⟨Duo.none,Duo.none,fun i => by
    cases h : sharedSlot i
    · exact (Link.fixed (none,0)).rename (by simp [Live.mirror,h,placeOf])
    exact (x.move i).rename (by simp [Live.mirror,h]),
    fun i => by
    cases h : sharedSlot i
    · exact (Operation.fixed .keep).rename (by simp [Live.mirror,h])
    exact (x.act i).rename (by simp [Live.mirror,h])⟩

end Wiring

namespace Access

end Access

namespace Link
variable {a : Sample → Ref} (q : Link m (d+65) a)

def hidden : Flag m (d+69) (fun x => absent (Access.sees x) (a x)) :=
  let y := Flag.choose (Flag.yes q.direction)
    ((Access.looksAt m true).widen (by omega)) ((Access.looksAt m false).widen (by omega))
  (Flag.both (q.peer.widen (by omega)) (Flag.neg y)).change (by
    intro t _
    dsimp only [absent]
    cases (a t).1 with
    | none => rfl
    | some k => cases k <;> rfl)

end Link
end
end Gacs.Paper.Uniform.Live
