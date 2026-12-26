module

public import Gacs.Paper.Uniform.LiveParityTiming

/-! §19.7. Prepare the actual scalar input in box 98. An
ordinary pass reads the prior low scalar. The Cpt pass copies
the deterministic prefix only. The separate random pass routes
one retained sample from address zero. Spare digits are zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

variable {D : Sample → Need} (u : Demand m 144 D)

def stop (u : Need) := Desk.stem Access.fixed u.level

def preparedBit (u : Need) : Act :=
  if u.scope.number = 0 then
    if u.addr.toNat ≤ stop u then .copy (none,low u.input.slot) else .fill false
  else if u.addr.toNat < stop u then .copy (some true,Ribbon.cpt) else .fill false

def prepareNarrow (u : Need) : Orders :=
  if u.scope.number = 6 then
    let f := Systematic.forward u.addr.toNat
    (write Systematic.relay f).act Header.prepared
      (if u.addr.toNat = stop u then f else .fill false)
  else write Header.prepared (preparedBit u)

def narrowHeader (u : Need) :=
  execute (Header.atLevel u.level u.output.slot) (low u.output.slot)
    u.age u.addr.toNat (prepareNarrow u)

def endAt : Form m 64 (fun t => stop (D t)) :=
  (Desk.beginWord m Access.fixed).widen.change
    (by intro t _; rw [stop,u.sameLevel])

def bitRow : Operation m 152 (fun t => preparedBit (D t)) :=
  let get := Operation.copy (Link.home ((Form.const 2).mul u.input.slot))
  let saved := Operation.choose (((coord u).le (endAt u)).widen (e:=148))
    get.widen (Operation.fixed (.fill false))
  let cpt := Operation.choose (((coord u).lt (endAt u)).widen (e:=148))
    (Operation.fixed (.copy (some true,Ribbon.cpt))) (Operation.fixed (.fill false))
  Operation.choose ((u.scope.eq (Form.const 0)).widen) saved cpt

def prepareRows : Wiring m 154 (fun t => prepareNarrow (D t)) :=
  let h := Systematic.hop u
  let g := Operation.choose (((coord u).eq (endAt u)).widen (e:=69))
    h (Operation.fixed (.fill false))
  let set := (line Systematic.relay h.widen).set Header.prepared g
  Wiring.choose ((u.scope.eq (Form.const 6)).widen (e:=152)) set.widen
    (line Header.prepared (bitRow u))

def narrowRows : Wiring m 198 (fun t => narrowHeader (D t)) :=
  issued u (headerTerms u) (slot u).widen (prepareRows u).widen

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

