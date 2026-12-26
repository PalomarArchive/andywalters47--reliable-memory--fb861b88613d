module

public import Gacs.Paper.Frontier.WorkBandLoader

/-! Narrow argument transfers on every floor. A previous occupied
call at the same address suffices for the length registers. The
old left transfer bit is used only when the left letter is visible. -/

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


def bareSocket (P : Tower) (n : ℕ) (z : (P.floor n).S) (left : Bool) : Pins :=
  ⟨fun k => (Caller.bank P n z).narrow (Live.low (Slot.arg k)),
   fun b => (Caller.bank P n z).narrow (Live.Ribbon.arg b),
   left,(cable P n z).2⟩

/-- The pins of a cell, painted by its own physical color at the color address. -/
def socket (P : Tower) (n : ℕ) (z : (P.floor n).S) (left : Bool) : Pins :=
  (bareSocket P n z left).brush
    (decide ((P.cell n z).2.core.val.addr.val.toNat = Desk.inkAt (P.lev n)))
    (P.cell n z).2.core.val.color

def localTime (P : Tower) (n : ℕ) (z : (P.floor n).S) :=
  (reading P n z - (P.lev n).compute) % Eval.span (P.lev n) - Desk.begin (P.lev n)

def relay (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S) (i : ℕ) :=
  ∃ l : Bool, ((P.cell n (q.side false)).2.kind.live → l = (cable P n (q.side false)).1) ∧
    cable P n y = (geometry P n).move i (localTime P n q.center) (socket P n q.center l)

def priorCell (P : Tower) (n : ℕ) (y : (P.floor n).S) :=
  ∃ q : Ten.Input (P.floor n).S, (P.cell n q.center).2.kind = .member ∧ Ten.produced (P.floor n).L (P.floor n).Tr q y

theorem baseMove {q : Caller.Source P} {y : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr q y)
    (spot : registeredAt P 0 i q.center) : relay P 0 q y i := by
  let h := neighborhood P.low (Caller.triple P q)
  have next : cable P 0 y = (Physical.work P.program.rules h).2 :=
    congrArg (fun z : Physical.Letter P.low => z.2.1.2.2) (Caller.baseRow step)
  let l := (Physical.plain (Physical.pages h)).left
  refine ⟨l,?_,?_⟩
  · intro on
    have other : (q.side false).2 = false := Bool.eq_false_iff.mpr (step.1.2 false)
    rw [Tower.cell,other] at on
    have live : (h.side false).1.2.kind.live := on
    simp only [l,Physical.plain,Physical.pages,live,↓reduceIte]
    rfl
  have addr : h.center.1.2.core.val.addr.val = i := by
    have e := spot.2
    rw [Tower.cell,Caller.oldTag step] at e
    exact e
  rw [next]
  delta Physical.work
  dsimp only
  have addr' : h.center.1.2.core.val.addr.val.toNat = i := by rw [addr,Int.toNat_natCast]
  have cell : P.cell 0 q.center = h.center.1 := by rw [Tower.cell,Caller.oldTag step]; rfl
  unfold socket localTime reading
  rw [cell,addr']
  rw [bareSocket,Caller.bank,Caller.oldTag step]
  rfl

theorem upperMove {q : Ten.Input (P.floor (n+1)).S} {y : (P.floor (n+1)).S}
    (eq : Equipped P v)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr q y)
    (spot : registeredAt P (n+1) i q.center)
    (live : (P.cell (n+1) y).2.kind ≠ .vac)
    (before : priorCell P (n+1) q.center)
    (a : Ten.Input (P.floor (n+2)).S) : relay P (n+1) q y i := by
  let x := Caller.upper P n q
  let b := eq.job (n+1) a
  have proper : (Template.next x).kind ≠ .vac := by
    erw [Caller.headReturned eq.rule step,p.chosen] at live
    exact live
  have seen : Seen v (message P (n+1) a) x := by
    refine ⟨⟨Caller.upper_clean step.1,proper,spot.1.trans_ne (by decide),reservedTape _ le_rfl⟩,b.shape _ rfl,rfl,?_⟩
    obtain ⟨prev,kind,op⟩ := before
    obtain ⟨g,f⟩ := Past.link eq.rule op
    refine ⟨_,g,f,Caller.upper_clean op.1,(Boot.wide Access.Local _ (reservedLow _ le_rfl)).1,?_⟩
    change (P.cell (n+1) prev.center).2.kind.live
    rw [kind];trivial
  have addr : Boot.ordinal x = i := by
    change (P.cell _ q.center).2.core.val.addr.val.toNat = i
    rw [spot.2,Int.toNat_natCast]
  refine ⟨(pins x.blur).left,?_,?_⟩
  · intro on
    obtain ⟨c,left⟩ := Caller.upper_seen q false on
    change x.blur.data.side false = _ at left
    change (Desk.plain x.blur).left = _
    unfold Desk.plain tips Eval.rest Eval.oldTrack Table.atPort Table.data
    simp only [Table.body,left]
    rfl
  rw [cable,Caller.upperRow eq.rule step]
  change written (machine v) x = _
  rw [seen.step b.job,addr,← sizeOfInput eq.rule]
  rfl

theorem move {q : Ten.Input (P.floor n).S} {y : (P.floor n).S}
    (eq : Equipped P v)
    (step : Ten.produced (P.floor n).L (P.floor n).Tr q y)
    (spot : registeredAt P n i q.center)
    (live : (P.cell n y).2.kind ≠ .vac)
    (before : priorCell P n q.center)
    (a : Ten.Input (P.floor (n+1)).S) : relay P n q y i := by
  cases n with
  | zero => exact baseMove step spot
  | succ n => exact upperMove eq step spot live before a

end
end Gacs.Paper.Frontier.WorkBand
