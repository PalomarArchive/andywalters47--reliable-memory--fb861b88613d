module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveRandomGates

/-! §19.7. Evaluate the old visible operand on the real line.
An update uses the retained bit at the first address, the left
neighbor elsewhere, and the same data as the literal program. -/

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

namespace Draw
variable {root : Turn.seat s.next x = 0}


def seenBits (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  marks (d.memo v x t i).narrow

def fromLeft (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  if i = 0 then (state v d x t).2 else (seenBits v d x t (i-1)).1

theorem broadcasted (advance : Bool) (b : Ten.Input View) (cfg : Config)
    (member : b.center.head.member = true) (live : (b.side false).head.live = true)
    (addr : b.center.head.addr = i) (age : b.center.head.age = Wave.count s i t)
    (c : cfg.setup = p.setup) (e : Budget p s)
    (lo : beginAge p s ≤ Wave.count s i t) (hi : Wave.count s i t < s.process) :
    marks (issueWith wires s cfg b false advance).mail.narrow =
      if Wave.count s i t < endAge p s then emit s i (oldBit b i) else marks b.center.old.narrow := by
  have j : (⟨s,b.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility b.center.head
      b.center.old.votes.order =
      (⟨s,i,p.setup⟩ : Visit).compute (clock s (Wave.count s i t)) := by
    rw [addr,c,Visit.issue,ite_eq_right (fun h => hi.not_ge (age ▸ h.1)),ite_eq_left member,age]
  have k := congrArg Task.pending j
  rw [remaining e lo] at k
  have young : b.center.head.age < s.process := by rw [age]; exact hi
  have late : s.compute ≤ b.center.head.age := by
    have base : s.compute ≤ Wave.origin s 2 := Nat.le_add_right _ _
    rw [age]; unfold beginAge pulse at lo; omega
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ late]
  simp only [rawIssue,k,Protection.before young]
  exact inputs b _ (fun a => (b.side a).head.live) live p s i _

variable (h : Colonies v d) (codec : p.codec = wires) (fund : Funded v (task y))
  (seat : Turn.seat s.next x = 0) (a : Wave.inside s.next i)
include h codec fund seat a

set_option maxHeartbeats 1200000 in
theorem step (lo : beginAge p s.next ≤ Wave.count s.next i t) (hi : t < entry s.next i) :
    seenBits v d x (t+1) i =
      if Wave.count s.next i t < endAge p s.next
      then emit s.next i (fromLeft v d x t i) else seenBits v d x t i := by
  have b := (Wave.arrival s.next a).2.1
  have clk := (h.sound t (hi.trans b) (Wave.warm (i:=i) (by unfold beginAge pulse Wave.origin at lo;omega))).clock
  have g := stages s.next
  have time : Wave.count s.next i t < s.next.process := by
    rw [entry_date] at hi
    unfold Wave.count;unfold date at hi;omega
  let z := d.site v x t i
  have age : (current z.blur).head.age = Wave.count s.next i t :=
    (Seed.located clk seat a).2.trans (Nat.mod_eq_of_lt (by omega))
  have addr : (current z.blur).head.addr = i := (Seed.located clk seat a).1
  have member : (current z.blur).head.member = true := by
    change decide (z.data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member clk x i)
  have cut : Access.cut z.blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have late : (current z.blur).head.age = s.next.U-1 := bad.1.1
    omega
  have lit : (Access.side false z.blur).head.live = true := by
    rw [(Access.sensed false z.blur).2.1]
    have on : (z.old.side false).2.kind.live := by
      have t₀ : (z.old.side false).2.kind = .member := (clk _).here
      rw [t₀];decide
    rw [Access.seen,Sample.seen,Control.masked]
    simp only [ite_eq_left on];exact decide_eq_true on
  have old : oldBit (looks (input z.blur)) i = fromLeft v d x t i := by
    unfold oldBit fromLeft
    by_cases e : i = 0
    · rw [ite_eq_left (show i.toNat = 0 by omega),ite_eq_left e]
      change ((current z.blur).old.retained && (current z.blur).head.addr == 0) = _
      rw [addr,e,beq_self_eq_true,Bool.and_true]
      change (d.memo v x t i).retained = _
      rw [e];rfl
    have n : i.toNat ≠ 0 := by have := a.1;omega
    rw [ite_eq_right e,ite_eq_right n]
    exact congrArg (fun w => w.narrow relay) (Seed.neighbor clk x i false)
  have q := Seed.returned clk x i fund
  have keys : seenBits v d x (t+1) i = marks (p.call z.blur).effect.mail.narrow :=
    Prod.ext (q.narrow relay (by decide)) (q.narrow randOut (by decide))
  rw [keys,Access.reply,cut,codec]
  refine (broadcasted (adv z.blur) (looks (input z.blur)) (p.cfg z.s) member lit addr age rfl (funded fund)
    lo time).trans ?_
  rw [old];rfl

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
