module

public import Gacs.Paper.Frontier.WorkBandFeeder

/-! On both physical and simulated floors the input track at a reset
is forced by the rule, given only the corresponding argument pin.
The program prefix, self-description and directory are not inputs. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


def cable (P : Tower) : ∀ n, (P.floor n).S → Tips
  | 0,z => (siteLetter P.low z.1).2.1.2.2
  | n+1,z => (Eval.projection Uniform.device (α := Eval.Buffer Tips)
      (t:=P.lev n) (u:=P.slots n) z.2).2.2

def argBits (P : Tower) (n : ℕ) (a : Ten.Input (P.floor (n+1)).S) :=
  Nine.inputsOf (Upper.triple (P.lev n) (P.slots n) a)

def pin (P : Tower) (n : ℕ) (a : Ten.Input (P.floor (n+1)).S)
    (i : ℕ) (y : (P.floor n).S) :=
  (geometry P n).base ≤ i → i < (geometry P n).reach →
    (cable P n y).2 = Nine.bitAt (argBits P n a) (i-(geometry P n).base)

def symbolAt (P : Tower) (n : ℕ) (a : Ten.Input (P.floor (n+1)).S) (i : ℕ) :=
  Nine.setup (Nine.bigger Uniform.device.work)
    (Nine.letters (Physical.headBits (P.lev n) P.program.rules ++ argBits P n a))
    (Physical.space (P.lev n) P.program.rules) i

theorem baseReset {q : Caller.Source P} {y : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr q y)
    (spot : registeredAt P 0 i q.center)
    (reset : (command P 0 q.center).reset = true)
    {a : Ten.Input (P.floor 1).S} (input : pin P 0 a i q.center) :
    scan P 0 y = symbolAt P 0 a i := by
  let h := neighborhood P.low (Caller.triple P q)
  have next : scan P 0 y = (Physical.work P.program.rules h).1 :=
    congrArg (fun z : Physical.Letter P.low => z.2.1.1) (Caller.baseRow step)
  have clock : (Live.clock P.low h.center.1.2.core.val.age.val).reset = true := by
    rw [command,Tower.cell,Caller.oldTag step] at reset
    exact reset
  have addr : h.center.1.2.core.val.addr.val = i := by
    have e := spot.2
    rw [Tower.cell,Caller.oldTag step] at e
    exact e
  have addr' : h.center.1.2.core.val.addr.val.toNat = i := by rw [addr,Int.toNat_natCast]
  rw [next]
  delta Physical.work
  dsimp only
  rw [ite_eq_left clock]
  change Physical.reset P.low P.program.rules h.center.1.2.core.val.addr.val.toNat (Physical.plain (Physical.pages h)).held = _
  rw [addr']
  apply Physical.installed
  intro b e
  have bit := input b e
  let k := i-(geometry P 0).base
  have bound : k < (argBits P 0 a).length := by
    simp only [argBits,Nine.inputsOf,List.length_append,List.length_ofFn]
    change _ < (geometry P 0).word + ((geometry P 0).word + (geometry P 0).word)
    change (geometry P 0).base ≤ i at b
    change i < (geometry P 0).base + 3*(geometry P 0).word at e
    unfold k;omega
  change (argBits P 0 a)[k]? = some (cable P 0 q.center).2
  rw [bit,Nine.bitAt]
  exact (List.getElem?_eq_getElem bound).trans (by rw [show i - _ = k from rfl,
    List.getElem?_eq_getElem bound,Option.getD_some])

theorem upperReset {q : Ten.Input (P.floor (n+1)).S} {y : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr q y)
    (spot : registeredAt P (n+1) i q.center)
    (live : (P.cell (n+1) y).2.kind.live)
    (reset : (command P (n+1) q.center).reset = true)
    {a : Ten.Input (P.floor (n+2)).S} (input : pin P (n+1) a i q.center)
    (job : Funded v (message P (n+1) a))
    (past : Desk.History v (Caller.upper P n q)) :
    scan P (n+1) y = symbolAt P (n+1) a i := by
  let x := Caller.upper P n q
  let z := message P (n+1) a
  have atSite : Boot.ordinal x = i := by
    change (P.cell _ q.center).2.core.val.addr.val.toNat = i
    rw [spot.2,Int.toNat_natCast]
  have read : pinRead v z x := by
    unfold pinRead z
    rw [atSite,←sizeOfInput same,triple]
    exact input
  have value := feederReady 0 job.job (x:=x) rfl (job.shape x rfl) past read
  rw [coded same,priced same,atSite] at value
  rw [startUpper same step live,Eval.refreshed,ite_eq_left ((reset_iff q).mp reset)]
  change Eval.init _ ((feeder (m:=m)).symbol x.blur) = _
  rw [value,Eval.symbolAt,symbolAt,argBits,Nine.setup]
  split <;> rfl

end
end Gacs.Paper.Frontier.WorkBand
