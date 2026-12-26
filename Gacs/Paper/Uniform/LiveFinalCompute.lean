module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveBankRead

/-! §19.7. At the last Compute age either all three
rounds are complete or the last result and random writes
are already over. No wire overwrites the Hold vote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

variable {root : Turn.seat s.next x = 0} {r : Fin 3}


private theorem lastTick (n z q : ℕ) (wide : 2+2*z+2*q ≤ n/3/4) (hq : 0 < q) :
    let w := n / 3
    let k := (n-1) % w
    3 ≤ (n-1) / w ∨ 3*(w/4)+2+2*z ≤ k := by
  have hw : 0 < n/3 := by omega
  by_cases c : 3*(n/3) ≤ n-1
  · exact Or.inl ((Nat.le_div_iff_mul_le hw).mpr c)
  have e : n-1 = (n/3-1) + n/3 * 2 := by omega
  right
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show n/3-1 < n/3 by omega)]
  omega

theorem finalBlank (a : Visit)
    (cost : 2+2*a.code+2*a.s.Q ≤ Eval.unit a.s) (t : ℕ) (k : t+1 = a.s.process) :
    a.compute (clock a.s t) = blank := by
  let c := clock a.s t
  have e : t-a.s.compute = a.s.compute - 1 := by
    have h : a.s.process = a.s.compute + a.s.compute := rfl
    omega
  have win : 3 ≤ c.round ∨ 3*c.unit+2+2*a.code ≤ c.tick := by
    dsimp [c,clock];rw [e]
    exact lastTick a.s.compute a.code a.s.Q cost (by have := (stages a.s).1; omega)
  change a.compute c = _
  unfold Visit.compute
  split
  · rfl
  rename_i n
  have small : ¬3 ≤ c.round := fun bad => n (by simp [bad])
  have enough := win.resolve_left small
  have stop : ¬(3*c.unit+2+a.code ≤ c.tick ∧ c.tick < 3*c.unit+2+2*a.code) := by omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [stop]

private theorem select (i : Ten.Input View) (o : Orders) (shown : Bool → Bool)
    (e : o.move 8 = none) :
    weave i (visible (merge (mirror (o.majority Slot.hold (Slot.vote 0) (Slot.vote 1)
        (Slot.vote 2))) {}) shown) 8 =
      Live.majority (i.center.old.narrow 10) (i.center.old.narrow 12) (i.center.old.narrow 14) := by
  have m : sharedSlot 8 = true := by decide
  have n : Ribbon.stored 8 = true := by decide
  have a : lines i.center 10 = i.center.old.narrow 10 := rfl
  have b : lines i.center 12 = i.center.old.narrow 12 := rfl
  have c : lines i.center 14 = i.center.old.narrow 14 := rfl
  simp [weave,visible,merge,mirror,Orders.majority,Orders.act,Slot.hold,Slot.box,Slot.vote,
    e,m,n,actBit,atSide,screen,absent,a,b,c]

theorem selectHold (advance : Bool) {i : Ten.Input View} {s : Level} (C : ℕ)
    (z : i.center.head.member = true) (stop : i.center.head.age+1 = s.process)
    (cost : 2+2*((C+42)*s.Q)+2*s.Q ≤ Eval.unit s) :
    (issueWith wires s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 8 =
      Live.majority (i.center.old.narrow 10) (i.center.old.narrow 12) (i.center.old.narrow 14) := by
  let y := i.center
  let j : Visit := ⟨s,y.head.addr,C⟩
  have b : j.issue (Access.utility s.next) y.head y.old.votes.order = blank := by
    rw [Visit.issue,ite_eq_right (fun h => (show y.head.age < j.s.process by
      change i.center.head.age < s.process;omega).not_ge h.1),ite_eq_left z]
    exact finalBlank j cost _ stop
  have hi := stages s
  have k : s.compute ≤ i.center.head.age := by omega
  have done : (clock s i.center.head.age).closing = true := decide_eq_true stop
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late s wires _ i false advance _ k]
  simp only [rawIssue]
  change (⟨s,i.center.head.addr,C⟩ : Visit).issue (Access.utility s.next)
    i.center.head i.center.old.votes.order = blank at b
  simp only [b,z,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,hold,done,
    Protection.before (show i.center.head.age < s.process by omega)]
  have u := Gacs.Paper.Uniform.Live.Deck23.spared s (ports i View.card) Slot.hold false (by decide)
  have stopMail (l : Latch) (u : Bool → Offer) (o : Orders) :
      getBoth s .guarded i.center.head.age l u o = o := by simp [getBoth,getSide,k]
  rw [stopMail]
  have early : (if (Reading.guarded == Reading.guarded) = true then Gacs.Paper.Uniform.Live.Deck23.stage s i
      else send s .guarded (ports i View.card) {}) = Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {} := Gacs.Paper.Uniform.Live.Deck23.stage_late s i k
  rw [early]
  exact select i (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {}) (fun j => (i.side j).head.live) (congrArg Prod.fst u)


end
end Gacs.Paper.Uniform.Live.Systematic
