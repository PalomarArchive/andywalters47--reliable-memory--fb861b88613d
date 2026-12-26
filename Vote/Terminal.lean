module

public import Gacs.Paper.Frontier.Proper
public import Vote.Goal
public import Vote.Pass
public import Gacs.Paper.Frontier.WorkBandTag

/-! CLAUDE_1, 22 December 2026. §§19.6–11, 20. An undamaged pass ends with the computed header of the
input it read. So the vote needs only that the two undamaged passes computed the same transition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover

/-- A word's decoded value at one pass is never one of the unused letters. -/
theorem Record.clean (p : Record e r) : j.proper p.arg := by
  have ok := Ribbon.physical_clean ((Ribbon.receiver305 g).headerWidth j.n)
    (Serving.snap j e.y p.dates (jobBegin j.s r 1))
    (fun d => Serving.snap j e.y p.dates (jobBegin j.s r (Record.column d))) p.pin
  have bare : Ten.clean j.U.L p.bare := ⟨ok.1,fun d => by
    have := ok.2 d
    cases d <;> exact this⟩
  exact ⟨Upper.dress_clean _ bare,Upper.tone_dress _ _,Upper.dress_matched _ _⟩

/-- Any later moment before the end of the round can serve as the end of the same pass. -/
theorem Record.cutLate (p : Record e r) (on : i < j.s.Q) (date : t ∈ Set.Icc p.a p.b)
    (before : Wave.origin j.s r + 3*Eval.unit j.s ≤ heightAt j e.y i t)
    (after : heightAt j e.y i t ≤ Wave.origin j.s r + Eval.span j.s) :
    ∃ f : Pass j e.y p.a p.b p.i r (j.RimStrip e.y p.a p.b p.i), f.cut = ⌊t⌋₊ := by
  let q := p.run
  let b := q.passage
  have c := (interval j.s r b.room).2.2.2
  have size := (stages j.s).1
  have paid : (q.stop : Time) ≤ t := by
    by_contra! h
    have lim := (q.range on).2
    unfold resetAge at lim
    have warm := b.heated on date.1 date.2 (by unfold resetAge;omega)
    have order : heightAt j e.y i t ≤ heightAt j e.y i q.stop :=
      b.strip.monotone on warm.le h.le q.done.ends
    omega
  have dist : heightAt j e.y 0 t ≤ heightAt j e.y i t+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows _ date).2.1
      on 0 (Nat.zero_lt_of_lt on) (by omega) (by omega)
  have bound : heightAt j e.y 0 ⌊t⌋₊ ≤ Wave.origin j.s r + Eval.span j.s + j.s.Q := by
    unfold heightAt Ballot.ageAt
    rw [←j.gridline]
    exact dist.trans (Nat.add_le_add_right after _)
  exact ⟨{ q with cut := ⌊t⌋₊, extendTo := (Nat.le_floor_iff zero_le).mpr paid, endDate := (Nat.floor_le zero_le).trans date.2, maxAge := bound },rfl⟩

abbrev issuedBy (z : Ten.Input j.U.S) :=
  (machine (Live.Recover.Receiver.literal 305 128)).updated (message (Ribbon.receiver305 g).design.toTower j.n z)

/-- The home word was occupied, and this transition keeps it occupied. -/
def Staying (z : Ten.Input j.U.S) : Prop :=
  (message (Ribbon.receiver305 g).design.toTower j.n z).data.center.2.1.kind ≠ .vac ∧
    (issuedBy (g:=g) z).kind ≠ .vac

/-- The header bits that any undamaged pass prints, whether its letter stays or leaves. -/
def Printed (e : j.RecoveryWindow) (z₀ : Ten.Input j.U.S) (r : Fin 3) (a b : Time) : Prop :=
  ∀ i < Banks.stem j.s, ∀ u ∈ Set.Icc a b,
    heightAt j e.y i u + 1 = Banks.openAt j.s r + 2*j.s.Q →
    Caller.Field.terminal (Ribbon.receiver305 g).frame j.n (j.h (point j e.y (i+1)) u) =
      Banks.bodyBit (Ribbon.receiver305 g) j z₀ i

theorem Record.printed (p : Record e r) : Printed e p.arg r p.a p.b := by
  let a := Ribbon.receiver305 g
  have w : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have h := Banks.size j.s p.run.passage.room
  intro i bit t date stamp
  have on := bit.trans (Banks.interior a j)
  have fee := (stages j.s).1
  unfold Banks.openAt at stamp
  obtain ⟨f,hf⟩ := p.cutLate on date (by omega) (by omega)
  obtain ⟨idx,place,wrote⟩ := Banks.headerBit (message (Assembly.receiver.design g).toTower j.n p.arg)
    (machine (Live.Recover.Receiver.literal 305 128)) ⟨i,bit⟩
  have e₁ := f.answerFrom (sized a) p.feeds p.beforeInit idx
  rw [hf,place,←j.gridline,wrote] at e₁
  have hh := terminalScan _ _ _ e₁
  have n : i < Banks.stem j.s + 1 := by omega
  have get (w : Strong.Word (Banks.stem j.s+1)) :
      w (Fin.castAdd 1 ⟨i,bit⟩) = Upper.readBit w i := by
    rw [Upper.readBit,dite_eq_left n];rfl
  exact hh.trans ((get (Finish.projected a j p.arg)).trans
    (congrArg (fun w => Upper.readBit w i) (Finish.forecast a j p.clean)))

theorem Record.terminal (p : Record e r) (stay : Staying (g:=g) p.arg) :
    Deposit.Charge.Any.Terminal e p.arg r p.a p.b := by
  let a := Ribbon.receiver305 g
  have w : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have h := Banks.size j.s p.run.passage.room
  refine ⟨p.printed,?_⟩
  intro t date low high
  have door := Orders.door (j:=j) (sized a) p.arg
  unfold Banks.openAt at low high
  have long : Live.Parity.Pulse.fee j.s = 347*j.s.Q := rfl
  obtain ⟨f,hf⟩ := p.cutLate door date (by omega) (by omega)
  obtain ⟨idx,site,yes⟩ := Orders.emit (sized a) stay.1 stay.2
  have e₁ := f.answerFrom (sized a) p.feeds p.beforeInit idx
  rw [hf,site,←j.gridline] at e₁
  exact terminalScan _ _ _ (e₁.trans (congrArg Nine.binaryLetter yes))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Desk Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {r m : Fin 3} {z₀ z₁ : Ten.Input j.U.S} {a b : Time}

/-- Only the computed transition matters, not the input behind it. -/
theorem Terminal.same (h : Terminal e z₁ r a b) (eq : j.U.Tr z₁ = j.U.Tr z₀) :
    Terminal e z₀ r a b := by
  refine ⟨fun i on u date stamp => (h.data i on u date stamp).trans ?_,h.live⟩
  unfold Banks.bodyBit
  exact congrArg (fun y => Upper.readBit (Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (false,y)) i) eq

/-- What is left to check about the two undamaged passes. -/
def Agree (h : Plan e) (z₀ : Ten.Input j.U.S) (m : Fin 3) : Prop :=
  ∀ r, r ≠ m → ∃ f : Shelter.Any.Record e r,
    f.i = h.pivot ∧ f.a = h.ca r ∧ f.b = h.cb r ∧ ¬risk e (h.ca r) (h.cb r) ∧
      Shelter.Any.Staying (g:=g) f.arg ∧ j.U.Tr f.arg = j.U.Tr z₀

theorem twin (h : Plan e) (both : Agree h z₀ m) : Twin h z₀ m := by
  intro r ne
  obtain ⟨f,i,l,r',dry,stay,eq⟩ := both r ne
  have term := (f.terminal stay).same eq
  rw [l,r'] at term
  exact ⟨dry,term,f.toFlight,i,l,r'⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.twin
