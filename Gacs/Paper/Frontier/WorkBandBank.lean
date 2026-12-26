module

public import Gacs.Paper.Frontier.WorkBandInlet

/-! §19.4. Read the packed bank after an actual lower switch. On the simulated floors the scalar write is obtained directly from the literal. Every old decoded latch is representable, even on a noncanonical tape. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

open Caller Caller.Field
theorem loadable (s : Level) (panel : Live.Panel) (x : ℕ) :
    (Store.latch s).ok (Store.load s panel x).latch :=
  ((Store.format s).valid (x%2^Store.size s)).2.1

theorem legalLatch (z : (P.floor n).S) (live : (P.cell n z).2.kind = .member) :
    (Store.latch (P.lev n)).ok (Caller.bank P n z).latch := by
  cases n with
  | zero =>
    have hz : z.2 = false := by
      by_contra! bad
      rw [Tower.cell,Bool.eq_true_of_not_eq_false bad] at live
      contradiction
    rw [Caller.bank,hz]
    exact loadable P.low _ _
  | succ n =>
    let x := Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0
    exact loadable (P.lev (n+1)) (Access.panel .center x) (Access.inner .center x)

theorem installedAt (same : P.program.rules = (machine v).rules Template.calls)
    {q : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr q z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (shape : Shape m (Caller.upper P n q)) :
    ∃ r, Caller.bank P (n+1) z = Store.load (P.lev (n+1)) r
      (Store.store (P.lev (n+1)) (p.call (Caller.upper P n q).blur).effect.mail) := by
  let x := Caller.upper P n q
  let g : Boot.Ports x := ⟨z.1,fun _ => z,fun _ => true⟩
  have h : (Template.next x).kind ≠ .vac := by
    erw [Caller.headReturned same step,p.chosen] at occupied
    exact occupied.1
  have eq : (z.1,Table.output (machine v) x) = z := Prod.ext rfl (Caller.upperRow same step).symm
  have obs : Boot.observe (machine v) x g =
      Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0 := by
    unfold Boot.observe g
    dsimp only
    rw [eq]
    rfl
  let y := Boot.observe (machine v) x g
  let r := Access.panel .center y
  let w := (p.call x.blur).effect.mail
  have e := v.scalar_written (extra m) (suffix m) x g shape (Caller.upper_clean step.1) h (Caller.priorCell step occupied) le_rfl
  have f : (current y).old = Store.load x.s r (Store.store x.s w) := by
    change Store.replace r ((Store.format x.s).get (Access.inner .center y % 2^Store.size x.s)) = _
    rw [show Access.inner .center y % 2^Store.size x.s = Store.store x.s w from e,
      Store.load,Nat.mod_eq_of_lt (Store.fits _ _)]
  refine ⟨r,?_⟩
  exact (congrArg (fun u => (current u).old) obs.symm).trans f

end Loading

end
end Gacs.Paper.Frontier.WorkBand
