module

public import Gacs.Paper.Uniform.LiveActBit

/-! I → F. The exact next writable scalar bit. A masked
move does not expose a lower-priority instruction on the
same terminal. Unstored pins are forcibly blanked. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Access

private theorem moving (f : Bool → Bool) (r : Ref → Bool) (old : Bool)
    (p : Move) (k : Act) :
    (if (placeOf p).1.isSome then (if absent f (placeOf p) then false else r (placeOf p))
     else actBit (fun a => if absent f a then false else r a) old k) =
      (match p.filter (fun q => f q.1) with
      | none => actBit r old (if p.any (fun q => !f q.1) then .fill false else screen f k)
      | some (j,z) => r (some j,z)) := by
  rcases p with _|⟨j,z⟩
  · exact (Live.screened k r old f).symm
  cases h : f j <;> simp [placeOf,absent,h,Option.filter,actBit]

theorem woven (x : Sample) (o : Orders) (i : ℕ) :
    (if !Ribbon.stored i then false
    else if o.put.any (fun t => t.2 == i) then false
    else if (placeOf (o.move i)).1.isSome then sensedBit x (placeOf (o.move i))
    else actBit (sensedBit x) ((current x).old.narrow i) (o.action i)) =
      weave (looks (input x)) (visible o (sees x)) i := by
  exact congrArg (fun b => if !Ribbon.stored i then false
    else if o.put.any (fun t => t.2 == i) then false else b)
    (moving (sees x) (raw x) ((current x).old.narrow i) (o.move i) (o.action i))

end Access

namespace Wiring

variable {m : ℕ} {v : Sample → Orders} (u : Wiring m 216 v)

def intercept (i : ℕ) :
    Flag m 221 (fun x => (v x).put.any (fun z => z.2 == i)) :=
  (Flag.both u.put.present.widen (u.put.slot.same (Form.const i))).change (by
    intro x _
    dsimp only
    cases (v x).put <;> rfl)

def weave (i : Fin Ribbon.count) :
    Flag m 246 (fun x => Live.weave (looks (Access.input x)) (Live.visible (v x)
      (Access.sees x)) i.val) :=
  let use := u.move i.val
  let value := (u.act i.val).run (Access.tap m none i).widen
  let bit := Flag.choose (Flag.yes use.peer).widen use.sample.widen value
  let post := Flag.choose (Flag.yes (u.intercept i.val)).widen (Flag.bit false) bit
  (Flag.choose (Flag.yes (Flag.bit (!Ribbon.stored i.val))) (Flag.bit false) post).change
    (fun x _ => congrArg Bool.toNat (Access.woven x (v x) i.val))

end Wiring
end
end Gacs.Paper.Uniform.Live
