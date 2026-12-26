module

public import Gacs.Paper.Uniform.LiveMerge

/-! I → F. The wide endpoint suppresses a missing peer.
The operand mask is derived from the actual §10 guard,
including the rewritten XOR and majority. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Operation

theorem guarded (f : Bool → Bool) (op : Act) :
    (if absent f (op.pin 0) then
       if op.opcode = 6 then andShown f (op.pin 1) (op.pin 2)
       else if op.opcode = 4 then copyShown f (op.pin 1) else .fill false
     else if absent f (op.pin 1) then
       if op.opcode = 6 then andShown f (op.pin 0) (op.pin 2)
       else if op.opcode = 4 then .copy (op.pin 0) else .fill false
     else if absent f (op.pin 2) then .and (op.pin 0) (op.pin 1)
     else op) = screen f op := by
  cases op <;> simp [Act.pin,Act.opcode,screen,copyShown,andShown,show absent f (none,0) = false by rfl]
  all_goals split_ifs <;> simp_all

variable {m d : ℕ} {v : Sample → Act} {a b : Sample → Ref}

def allowCopy (u : Link m (d+65) a) :
    Operation m (d+71) (fun t => copyShown (Access.sees t) (a t)) :=
  choose (Flag.yes u.hidden) (fixed (.fill false)) (copy (u.widen (by omega)))

def allowBoth (u : Link m (d+65) a) (v : Link m (d+65) b) :
    Operation m (d+73) (fun t => andShown (Access.sees t) (a t) (b t)) :=
  choose (Flag.yes (Flag.either u.hidden v.hidden)) (fixed (.fill false))
    (and (u.widen (by omega)) (v.widen (by omega)))

def guard (u : Operation m (d+65) v) :
    Operation m (d+79) (fun t => screen (Access.sees t) (v t)) := by
  let a := u.source 0
  let b := u.source 1
  let c := u.source 2
  let isVote := u.code.eq (Form.const 6)
  let isXor := u.code.eq (Form.const 4)
  let takeB := choose (isXor.widen (by omega)) (allowCopy b) (fixed (.fill false))
  let takeA := choose (isXor.widen (e := d+71) (by omega))
    (copy (a.widen (by omega))) (fixed (.fill false))
  let missA := choose (isVote.widen (by omega)) (allowBoth b c) takeB
  let missB := choose (isVote.widen (by omega)) (allowBoth a c) takeA
  let last := choose ((Flag.yes c.hidden).widen (e := d+73) (by omega))
    (and (a.widen (by omega)) (b.widen (by omega))) (u.widen (by omega))
  let next := choose ((Flag.yes b.hidden).widen (by omega)) missB last
  exact (choose ((Flag.yes a.hidden).widen (by omega)) (missA.widen (by omega)) next).rename
    (fun t _ => guarded (Access.sees t) (v t))

end Operation

namespace Wiring

variable {m d : ℕ} {v : Sample → Orders}

def visible (q : Wiring m (d+65) v) :
    Wiring m (d+81) (fun t => Live.visible (v t) (Access.sees t)) := by
  refine ⟨q.put.widen (by omega),q.get.widen (by omega),?_,?_⟩
  · intro i
    let old := q.move i
    let a := Link.choose (Flag.yes old.hidden) (Link.fixed (none,0)) (old.widen (by omega))
    exact (a.widen (by omega)).rename (by
      intro t
      simp only [Live.visible]
      cases (v t).move i with
      | none => rfl
      | some p =>
        rcases p with ⟨b,n⟩
        cases h : Access.sees t b <;> simp [placeOf,absent,h,Option.filter])
  intro i
  let hide := (q.move i).hidden
  exact (Operation.choose ((Flag.yes hide).widen (by omega)) (Operation.fixed (.fill false))
    (q.act i).guard).rename (by
      intro t _
      simp only [Live.visible]
      cases (v t).move i <;> rfl)

end Wiring
end
end Gacs.Paper.Uniform.Live
