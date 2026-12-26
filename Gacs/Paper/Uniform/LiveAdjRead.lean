module

public import Gacs.Paper.Uniform.LiveParityLiteral
public import Gacs.Paper.Frontier.RelayBit

/-! §19.3. Isolated repair candidate. The existing protected bank and
all other scopes must stay unchanged. No extra request or phase. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve Template Access Parity
open scoped Classical
noncomputable section

def direct (u : Need) : Orders :=
  if u.scope.number = 3 then write u
  else if u.scope.number = 4 then write u
  else Syntax.narrow u

variable {m : ℕ} {D : Sample → Need} (u : Demand m 144 D)

def railCode : Form m 156 (fun t => rail (D t)) :=
  Form.choose (((Form.const 4).le u.output.name).widen (e:=154))
    (((Form.const 2).mul ((Form.const 21).add u.output.name)).widen) (Systematic.address u.input)

def gateCode : Operation m 164
    (fun t => gate (D t).level.Q (D t).addr.toNat (D t).age
      (rail (D t)) (Systematic.pin (D t).output)) :=
  let a := Systematic.address u.output
  let l := (Link.remote (Flag.bit false) a).widen (e:=156)
  let r := (Link.remote (Flag.bit true) a).widen (e:=156)
  let h := (Link.home a).widen (e:=156)
  let c := Link.home (railCode u)
  let q := (Syntax.cells u).widen (e:=144)
  let i := (Systematic.location u).widen (e:=144)
  let pos := (Form.const 2).mul i
  let theta := u.tick.widen (e:=145)
  let left := pos.lt q.widen
  let middle := pos.lt (q.add (Form.const 2))
  let ltag := Operation.choose ((((Form.const 4).mul i).le q.widen).widen (e:=156))
    (Operation.copy c) (Operation.copy l)
  let rtag := Operation.choose ((((Form.const 3).mul q).le ((Form.const 4).mul i)).widen (e:=156))
    (Operation.copy c) (Operation.copy r)
  let goL := Operation.choose ((theta.widen.eq (q.widen.add pos)).widen (e:=158))
    ltag (Operation.choose (((theta.add pos).eq ((Form.const 6).mul q).widen).widen (e:=156))
      (Operation.copy r) (Operation.copy h))
  let goR := Operation.choose (((theta.add pos).eq ((Form.const 3).mul q).widen).widen (e:=158))
    rtag (Operation.choose ((theta.widen.eq (((Form.const 4).mul q).add pos)).widen (e:=156))
      (Operation.copy l) (Operation.copy h))
  let center := Operation.choose ((theta.widen.eq (((Form.const 2).mul q).add (Form.const 4))).widen (e:=158))
    ((Operation.vote l c r).widen) ((Operation.copy h).widen)
  Operation.choose (left.widen (e:=162)) goL.widen
    (Operation.choose (middle.widen (e:=160)) center goR)

def isTally : Test m 150 (fun t => tallies (D t)) :=
  (Test.both (u.input.name.eq (Form.const 0)) (u.input.slot.eq (Form.const (Slot.flagCheck 0)))).widen

def operationCode : Operation m 166 (fun t => operation (D t)) :=
  Operation.choose ((isTally u).widen (e:=164)) (Operation.fixed ballot) (gateCode u)

def jobCode : Wiring m 169 (fun t => write (D t)) :=
  Wiring.write (d:=162) Wiring.clear ((Systematic.address u.output).widen) ((operationCode u).widen)

def ordinary : Wiring m 200 (fun t => direct (D t)) :=
  let right := Syntax.branch ((u.scope.eq (Form.const 4)).widen (e:=198))
    (jobCode u).widen (Syntax.scalarRows u)
  Syntax.branch ((u.scope.eq (Form.const 3)).widen (e:=198)) (jobCode u).widen right

end
end Gacs.Paper.Uniform.Live.RelayVote
