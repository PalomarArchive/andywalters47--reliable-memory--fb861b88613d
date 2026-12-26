module

public import Vote.Buffer
public import Gacs.Paper.Frontier.CurtainRun
public import Gacs.Paper.Frontier.BankWord

/-! CLAUDE_1, 22 December 2026. §§19.11, 20.2. The last local step of the lab's struck-pass vote, for a
general recovery window: two undamaged passes with one computed header leave one word in the marked
bank and one pulse word in every undamaged vote bank, outside one common pair of short stretches. -/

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

variable {scar : Fin 2 → ℕ}

/-- One pair of exceptional stretches serves every pass and every later reading. -/
theorem cover (h : Plan e) : ∃ scar, Covered h scar := by
  let A := Ribbon.receiver305 g
  obtain ⟨scar,keep⟩ := Curtain.run (j:=j) (e:=e) A.scale A.margins.smallGap A.width h.above
  refine ⟨scar,fun p away d a b ua ab last dry => ?_⟩
  exact keep p.val away p.isLt d.val (d.isLt.trans_eq (Height.width j.s A.scale)) a b ua ab last dry

theorem nearWord (u : Bool) (x : Parity.Plane)
    (near : ∀ p : Banks.Place j.s, Twenty.outside scar p.val →
      Banks.stripe (picked g) j Slot.buffer x p =
        (packet (picked g) j).code.encode (Banks.group (picked g) j (Banks.impulse j.s u)) p) :
    apart 4 (Six.saved j.s (picked g).degree x) (Six.coded (picked g).scale u) := by
  let y := Banks.stripe (picked g) j Slot.buffer x
  let z := (packet (picked g) j).code.encode (Banks.group (picked g) j (Banks.impulse j.s u))
  let f := Live.Recover.single (d:=degree j.s (picked g).degree) (N:=checks j.s+8)
  have left : f y = Six.saved j.s (picked g).degree x :=
    Ribbon.asWord (s:=j.s) (l:=Slot.buffer) (t:=0) (picked g).scale x
  have right : f z = Six.coded (picked g).scale u :=
    Live.Recover.encode (header_room j.s (picked g).scale) (Six.impulse j.s (picked g).degree u)
  have close : burst 2 2 (f y) (f z) := by
    refine ⟨scar,fun i ne => ?_⟩
    by_contra! far
    refine ne (congrArg (fun q => RS.Stripes.stripe q 0) (near i ?_))
    rintro k ⟨lo,hi⟩
    exact (far k lo).not_gt hi
  rw [← left,← right]
  exact burst_apart close

/-- One symbol of a bank is fixed by its own columns. -/
theorem symbolAt (x : ℕ → ℕ → Bool) (l : ℕ) (p : Banks.Place j.s)
    (w : Twenty.symbols (packet (picked g) j))
    (h : ∀ d : Banks.Digit j.s (picked g).degree,
      x (Banks.column p d) (Slot.box l (Banks.upper p)) = Banks.atBit (picked g) j p d w) :
    Banks.stripe (picked g) j l x p = w p := by
  apply RS.Stripes.equal
  intro c
  have z : c = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ c 0
  rw [z]
  funext d
  exact (Banks.test (picked g) j x l p d).symm.symm.trans (h d)

/-- The four inputs of the lab's output theorem, from one computed header. -/
theorem four (h : Plan e) (both : Twin h z₀ m) :
    ∃ snap scar, Four h z₀ snap scar ∧ Covered h scar ∧
      ∀ p : Banks.Place j.s, Twenty.outside scar p.val → ∀ d : Banks.Digit j.s (picked g).degree, Path h (Banks.column p d) snap := by
  obtain ⟨snap,seen⟩ := reading h
  obtain ⟨scar,space⟩ := cover h
  have regs := receipts both space
  refine ⟨snap,scar,⟨seen,?_,fun k dry => accepted h dry,?_,?_,?_⟩,space,?_⟩
  · intro p away d t date
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.station seen date.1 date.2
  · rintro ⟨k,wet⟩ l dry
    have early : ¬risk e (h.ca 2) (h.cb 2) := fun hit => h.across 2 k hit (not_not.mp wet)
    refine nearWord (scar:=scar) (coin h) _ fun p away => ?_
    refine symbolAt _ Slot.buffer p _ fun d => ?_
    obtain ⟨u,pair⟩ := regs p away d
    exact buffered early (space p away d) pair dry
  · intro p away
    refine (congrFun (Banks.observedRail (picked g) j _) p).trans (symbolAt _ markedSlot p _ fun d => ?_)
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.marked seen
  · intro k dry p away
    refine (congrFun (Banks.observedRail (picked g) j _) p).trans (symbolAt _ (Slot.vote k.val) p _ fun d => ?_)
    obtain ⟨u,pair⟩ := regs p away d
    exact vote dry pair seen z₀
  · intro p away d
    obtain ⟨u,pair⟩ := regs p away d
    exact pair.path.later (((pair.early 2).trans ((h.process 2).order.trans seen.past)).le) seen.until

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.four
