module

public import Vote.Retain
public import Vote.Bridge
public import Wait.QuitPrint
public import Wait.QuitWave
public import Wait.QuitPair

/-! CLAUDE_1 (helper), 23 December 2026. §§19.7, 19.11–12. Two undamaged passes that print the leave tag:
every column outside the common stretches takes the leave tag and keeps it, and Hold has the code of the new
letter without its coin from Process up to the summit of the work period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.Quit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}

open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}
variable {scar : Fin 2 → ℕ}

/-- Outside one pass, the two others are undamaged flights of this schedule, print the same data and
print the leave tag. -/
def Twin (h : Plan e) (z₀ : Ten.Input j.U.S) (m : Fin 3) : Prop :=
  ∀ r, r ≠ m → ¬risk e (h.ca r) (h.cb r) ∧ Shelter.Any.Printed e z₀ r (h.ca r) (h.cb r) ∧
    Shelter.Any.Leaving e r (h.ca r) (h.cb r) ∧
    ∃ f : Flight j e.y e.a e.u e.v r, f.i = h.pivot ∧ f.a = h.ca r ∧ f.b = h.cb r

/-- One leave tag and one data bit on one column, from their actual writes. -/
structure Found (h : Plan e) (i : ℕ) (bit value : Bool) (r : Fin 3) (u : Time) : Prop where
  road : Path h i u
  early : ∀ k, u < h.pa k
  when : age e i u = Banks.openAt j.s r + Pulse.fee j.s
  saved : Banks.Patch.Quit.stated j.s r bit value (age e i u) (mem e i u)

theorem Found.toLater (got : Found h i bit value r u) (le : u ≤ t)
    (last : t < h.summit) (early : age e i t + 1 < j.s.process) :
    Banks.Patch.Quit.stated j.s r bit value (age e i t) (mem e i t) := by
  refine got.road.advance le last
    (fun d y => d+1 < j.s.process → Banks.Patch.Quit.stated j.s r bit value d y)
    (fun _ => got.saved) ?_ early
  intro v dv d y inc up move saved hi
  exact Banks.Patch.Quit.keptOne got.road.on (funded j) (picked g).scale inc hi move (saved (by omega))

theorem tape {B : Prop} (job : Pass j e.y (h.ca r) (h.cb r) h.pivot r B)
    (dry : ¬risk e (h.ca r) (h.cb r))
    (data : Shelter.Any.Printed e z₀ r (h.ca r) (h.cb r))
    (printed : Shelter.Any.Leaving e r (h.ca r) (h.cb r))
    (paid : Holds h (Banks.column p d)) :
    ∃ u, Found h (Banks.column p d) (Banks.upper p) (payload z₀ p d) r u := by
  let i := Banks.column p d
  let l := Banks.openAt j.s r + Pulse.fee j.s
  let u := Caller.Field.moment (picked g) j e.y (h.ca r) (h.cb r) i l
  have on : i < j.s.Q := Banks.below (picked g) j p d
  have z := roundZone h dry
  have first : Banks.openAt j.s r ≤ l := Nat.le_add_right _ _
  have last : l ≤ Banks.openAt j.s r + 2*Pulse.fee j.s := by unfold l;omega
  have q := (Banks.Patch.ticks (picked g) j z).cut i on l first last
  have date : u ∈ Set.Icc (h.ca r) (h.cb r) := q.1
  have stamp : heightAt j e.y i u = l := q.2.1
  have pin : Wave.mouth j.s+1 < j.s.Q :=
    WorkBand.Orders.door (j:=j) (WorkBand.sized (picked g)) z₀
  have ready : Crossing.ready j.s r i ≤ l := by
    have size := (stages j.s).1
    have fee : 16*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Live.Visit.code];omega
    change Crossing.ready j.s r i ≤ Ballots.beginAge j.s r + Pulse.fee j.s
    unfold Crossing.ready Ballots.hops
    split <;> omega
  have order := Banks.Patch.Quit.atWrite job z pin printed.low printed.high i on u date
    (stamp.symm ▸ ready) (show heightAt j e.y i u ≤ l from stamp.le)
  have header := depositHeader (picked g) j z z₀ data
  have word := writeBody (picked g) j z z₀ header
  have out := Banks.test (picked g) j
    (Banks.row (picked g) j e.y (h.ca r) (h.cb r) l) (Slot.vote r.val) p d
  have physical := Banks.rowOn (picked g) j (o:=e.y) (lo:=h.ca r) (hi:=h.cb r) (i:=i)
    (d:=l) (Banks.store (Slot.vote r.val) (Banks.slotBound (some r)) (Banks.upper p))
  exact ⟨u,begins _ on paid dry date (first.trans_eq stamp.symm),
    fun k => date.2.trans_lt (beforePass h r k),stamp,stamp.symm.le,order,
      (out.trans physical).symm.trans (congrArg (Banks.atBit (picked g) j p d) word)⟩

/-- Both leave tags and data bits on one column, from the later of the two writes. -/
structure Joined (h : Plan e) (i : ℕ) (bit value : Bool) (m : Fin 3) (u : Time) : Prop where
  path : Path h i u
  early : ∀ k, u < h.pa k
  records : Banks.Patch.Quit.Pair j.s m bit value (age e i u) (mem e i u)

theorem joined (left : Found h i bit value (alternative m false) u)
    (right : Found h i bit value (alternative m true) v) :
    Joined h i bit value m (max u v) := by
  have a : age e i u + 1 < j.s.process := left.when.symm ▸ arrived _ (funded j)
  have b : age e i v + 1 < j.s.process := right.when.symm ▸ arrived _ (funded j)
  have p : Path h i (max u v) := left.road.later (le_max_left _ _)
    (max_lt left.road.before right.road.before)
  have high : age e i (max u v) + 1 < j.s.process := by
    rcases le_total u v with l|l
    · rw [max_eq_right l];exact b
    rw [max_eq_left l];exact a
  have both (r : Fin 3) (ok : r ≠ m) :
      Banks.Patch.Quit.stated j.s r bit value (age e i (max u v)) (mem e i (max u v)) := by
    have other : ∀ r m : Fin 3, r ≠ m → r = alternative m false ∨ r = alternative m true := by decide
    rcases other r m ok with rfl|rfl
    · exact left.toLater (le_max_left _ _) p.before high
    exact right.toLater (le_max_right _ _) p.before high
  exact ⟨p,fun k => max_lt (left.early k) (right.early k),
    fun r ne => (both r ne).1,fun r ne => (both r ne).2.1,fun _ r ne => (both r ne).2.2,
    fun _ => by omega,fun _ => by omega⟩

theorem Joined.atTime (pair : Joined h i bit value m u) (lt : u ≤ t) (last : t < h.summit) :
    Banks.Patch.Quit.Pair j.s m bit value (age e i t) (mem e i t) := by
  refine pair.path.advance lt last (Banks.Patch.Quit.Pair j.s m bit value) pair.records ?_
  exact fun _ _ _ _ inc up move p => p.next pair.path.on (funded j) (picked g).scale inc up move

/-- **Hold keeps the printed bit after Process.** -/
theorem Joined.kept (pair : Joined h i bit value m u) (seen : Reading h v)
    (le : v ≤ t) (last : t < h.summit) :
    (mem e i t).narrow (Slot.box Slot.hold bit) = value := by
  have day : u ≤ v := ((pair.early 2).trans ((h.process 2).order.trans seen.past)).le
  have av := seen.available pair.path.on
  have cal := Crossing.relative j.s
  have fund := Crossing.funded (picked g) j
  unfold Crossing.doneAt at fund
  have start : j.s.process ≤ age e i v := cal.1.trans av.1
  have top : age e i v < j.s.growing := by
    have hi : age e i v ≤ Crossing.tallyAt j.s := av.2
    have one : Crossing.tallyAt j.s + j.s.Q = Crossing.installAt j.s := cal.2.2.1
    have two : Crossing.installAt j.s + j.s.Q = Crossing.commitAt j.s := cal.2.2.2
    have room : Crossing.commitAt j.s + j.s.Q < j.s.growing := fund
    omega
  have base := (pair.atTime day seen.until).held start top
  refine (Crossing.keptPitch (a:=picked g) (j:=j) (o:=e.y) (i:=i) bit
    (pair.path.life.during day le last.le)
    (fun w dw => pair.path.low w ⟨day.trans dw.1,dw.2.trans_lt last⟩) ?_).trans base
  intro w dw
  have late := start.trans (pair.path.mono _ _ day dw.1 (dw.2.trans last).le)
  exact ⟨late,(pair.atTime (day.trans dw.1) (dw.2.trans last)).live late⟩

theorem registers (both : Twin h z₀ m) (paid : Holds h (Banks.column p d)) :
    ∃ u, Joined h (Banks.column p d) (Banks.upper p) (payload z₀ p d) m u := by
  have one (r : Fin 3) (ne : r ≠ m) : ∃ u, Found h (Banks.column p d) (Banks.upper p)
      (payload z₀ p d) r u := by
    obtain ⟨dry,data,term,f,index,l,r'⟩ := both r ne
    have port := f.run
    rw [l,r',index] at port
    exact tape port dry data term paid
  have sides : ∀ m : Fin 3, alternative m false ≠ m ∧ alternative m true ≠ m := by decide
  obtain ⟨u,left⟩ := one _ (sides m).1
  obtain ⟨v,right⟩ := one _ (sides m).2
  exact ⟨_,joined left right⟩

/-- **Hold has the code of the new letter, without its coin, on every column outside the mask,
from the reading to the summit.** -/
theorem raw (both : Twin h z₀ m) (space : Covered h scar) {snap : Time} (seen : Reading h snap) :
    RawHold h (output z₀ false) snap scar := by
  intro f away k t le last y _
  obtain ⟨u,pair⟩ := registers (d:=k) both (space f away k)
  have eq := pair.kept seen le last
  refine Eq.trans ?_ eq
  have up : decide (¬f.val < checks j.s) = Banks.upper f := by
    unfold Banks.upper
    by_cases lt : f.val < checks j.s <;> simp [lt]
  rw [up]
  rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.Quit

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.Quit.raw
