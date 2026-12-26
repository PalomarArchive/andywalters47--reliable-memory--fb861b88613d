module

public import Gacs.Paper.Uniform.LiveRandomStep

/-! §19.7 → §19.11. An induction on actual physical calls
charges a hop across each address. The initial arbitrary relay
contents disappear. Later reads can only repeat the same bit,
even after the sender's last active call. -/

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


variable (h : Colonies v d) (codec : p.codec = wires) (fund : Funded v (task y))
  (seat : Turn.seat s.next x = 0)
include h codec fund seat

private theorem early (a : Wave.inside s.next i) (lo : together p s.next + i.toNat < t)
    (hi : t ≤ through p s.next) :
    seenBits v d x t i = emit s.next i (d.coins (first p s.next) x) := by
  have e := funded fund
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have time : t < through p s.next := hi
    have begin : together p s.next ≤ t := by omega
    have k := middle a begin time
    rw [step h codec fund seat a k.1 (time.trans (lasts e i)),ite_eq_left k.2]
    apply congrArg
    rw [fromLeft]
    split
    · have w : Wave.inside s.next 0 := by have := a.1;have := a.2;unfold Wave.inside;omega
      have m : first p s.next < t := by
        have := sides _ _ w
        unfold first date;unfold together beginAge at begin;omega
      exact congrArg Prod.snd (selected fund seat d m (middle w begin time).2
        (time.trans (before e)).le)
    rename_i ne
    have b : Wave.inside s.next (i-1) := by unfold Wave.inside at *;omega
    exact congrArg Prod.fst (ih b (by have := a.1;omega) time.le)

theorem arriving (a : Wave.inside s.next i) :
    seenBits v d x (through p s.next) i = emit s.next i (d.coins (first p s.next) x) := by
  apply early h codec fund seat a _ le_rfl
  unfold Wave.inside at a; unfold through;omega

theorem remains (a : Wave.inside s.next i) (lo : through p s.next ≤ t)
    (hi : t ≤ entry s.next i) :
    seenBits v d x t i = emit s.next i (d.coins (first p s.next) x) := by
  have e := funded fund
  induction t, lo using Nat.le_induction generalizing i with
  | base => exact arriving h codec fund seat a
  | succ t lo ih =>
    have later : beginAge p s.next ≤ Wave.count s.next i t := by
      have := sides _ _ a
      unfold through together at lo;unfold Wave.count;omega
    have b : t < entry s.next i := hi
    rw [step h codec fund seat a later b]
    split
    · rename_i ongoing
      have time : t < 132*s.next.process := by
        have g := tailRoom e
        have u := (Wave.room s.next 2).1
        have k := sides _ _ a
        unfold Wave.count at ongoing;omega
      apply congrArg
      rw [fromLeft]
      split
      · rename_i z
        rw [z] at ongoing
        exact congrArg Prod.snd (selected fund seat d ((paidSample p s.next).trans_le lo)
          ongoing time.le)
      have left : Wave.inside s.next (i-1) := by unfold Wave.inside at *;omega
      have ok : t ≤ entry s.next (i-1) := by rw [entry_date];unfold date;omega
      exact congrArg Prod.fst (ih left ok)
    exact ih a b.le

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
