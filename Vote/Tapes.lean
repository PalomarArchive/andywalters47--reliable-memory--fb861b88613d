module

public import Vote.Join

/-! CLAUDE_1, 22 December 2026. The lab's ChargeTapes for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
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

def payload (z₀ : Ten.Input j.U.S) (p : Banks.Place j.s) (d : Banks.Digit j.s (picked g).degree) :=
  Banks.atBit (picked g) j p d ((packet (picked g) j).code.encode
    (body (picked g) j (output z₀ false)))

theorem tape {B : Prop} (job : Pass j e.y (h.ca r) (h.cb r) h.pivot r B)
    (dry : ¬risk e (h.ca r) (h.cb r))
    (printed : Terminal e z₀ r (h.ca r) (h.cb r))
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
  have order := atWrite job z pin printed.live i on u date (stamp.symm ▸ ready)
    (show heightAt j e.y i u ≤ l from stamp.le)
  have header := depositHeader (picked g) j z z₀ printed.data
  have word := writeBody (picked g) j z z₀ header
  have out := Banks.test (picked g) j
    (Banks.row (picked g) j e.y (h.ca r) (h.cb r) l) (Slot.vote r.val) p d
  have physical := Banks.rowOn (picked g) j (o:=e.y) (lo:=h.ca r) (hi:=h.cb r) (i:=i)
    (d:=l) (Banks.store (Slot.vote r.val) (Banks.slotBound (some r)) (Banks.upper p))
  exact ⟨u,begins _ on paid dry date (first.trans_eq stamp.symm),
    fun k => date.2.trans_lt (beforePass h r k),stamp,stamp.symm.le,order,
      (out.trans physical).symm.trans (congrArg (Banks.atBit (picked g) j p d) word)⟩

theorem registers (both : Twin h z₀ m) (paid : Holds h (Banks.column p d)) :
    ∃ u, Joined h (Banks.column p d) (Banks.upper p) (payload z₀ p d) m u := by
  have one (r : Fin 3) (ne : r ≠ m) : ∃ u, Found h (Banks.column p d) (Banks.upper p)
      (payload z₀ p d) r u := by
    obtain ⟨dry,term,f,index,l,r'⟩ := both r ne
    have port := f.run
    rw [l,r',index] at port
    exact tape port dry term paid
  have sides : ∀ m : Fin 3, alternative m false ≠ m ∧ alternative m true ≠ m := by decide
  obtain ⟨u,left⟩ := one _ (sides m).1
  obtain ⟨v,right⟩ := one _ (sides m).2
  exact ⟨_,joined left right⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
