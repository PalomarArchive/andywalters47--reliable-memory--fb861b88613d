module

public import Gacs.Paper.Uniform.LiveRows

/-! I → F. The eight two-band transport outputs.
Moving an old message writes a peer descriptor, whereas
issuing or expiring one changes the local gate. All eight
tests use the incoming registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Action
variable {m d : ℕ} {a : Sample → Mutation} {v : Sample → Orders}

def transport (u : Action m (d+1) a) (k l : Bool) (f : Field)
    (b : Wiring m (d+3) v) :
    Wiring m (d+5) (fun t => (a t).write k l f (v t)) := by
  let dst := track k l f
  let empty : Wiring m (d+1) (fun _ => {}) := Wiring.clear
  let post := empty.pair dst (if f == .pay then Slot.display k else Slot.util)
  let move := Wiring.transfer dst (!k) u.source b
  let clear := empty.fill dst false
  let gate := Flag.either u.holds u.moved
  let fresh := Wiring.choose (Flag.yes u.posted) post clear
  refine ⟨b.put.widen (by omega) |>.rename ?_,b.get.widen (by omega) |>.rename ?_,?_,?_⟩
  · intro t _; cases a t <;> rfl
  · intro t _; cases a t <;> rfl
  · intro i
    exact (Link.choose ((Flag.yes u.moved).widen (by omega)) (move.move i) (b.move i)).rename
      (by intro t; cases a t <;> rfl)
  intro i
  by_cases h : i = Slot.box dst true ∨ i = Slot.box dst false
  · let s := Operation.choose (Flag.yes gate) (b.act i) (fresh.act i)
    exact s.rename (by
      intro t _
      cases a t <;> rcases h with h|h <;>
        simp only [Mutation.write,Mutation.holds,Mutation.posted,Mutation.moved,
          Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte,
          Orders.act,Orders.pair,Orders.take,Orders.constant,dst] at *
      all_goals simp [h,Slot.box,Bool.toNat])
  push Not at h
  exact ((b.act i).widen (by omega)).rename (by
    intro t _
    dsimp only [dst] at h
    cases a t <;> simp [Mutation.write,Orders.act,Orders.pair,Orders.take,Orders.constant,h])

end Action
end
end Gacs.Paper.Uniform.Live
