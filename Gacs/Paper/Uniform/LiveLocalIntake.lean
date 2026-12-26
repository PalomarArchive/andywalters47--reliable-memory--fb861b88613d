module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalProvenance

/-! §18.5. At a moving age the sender can only touch an
internal mailbox before the local receive. For a stack
receiver no simultaneous post can alter the old low source. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {L : Place} {k : ℕ}

structure Posted (c : Copy) (o : Orders) : Prop where
  low : ∀ z, o.put = some z → z.2 = c.inner
  fromBank : ∀ w, c.src.place = .bank w → o.put = none
  empty : o.get = none
  still : ∀ z, z < 60 → Quiet.line o z = Mail.idle

theorem highEnough (c : Copy) : 60 ≤ c.inner := by
  unfold Copy.inner;cases c.travel <;> decide

namespace Posted
variable {o : Orders} (g : Posted c o)
include g

theorem act (u : Act) : Posted c (o.act c.inner u) := by
  refine ⟨g.low,g.fromBank,g.empty,fun z h => ?_⟩
  exact (Quiet.act _ _ _ (h.trans_le (highEnough c)).ne).trans (g.still _ h)

theorem write (m : Mutation) : Posted c (c.write m o) := by
  cases m with
  | keep => exact g
  | clear => exact g.act _
  | post e =>
    simp only [Copy.write]
    split
    next z a =>
      refine ⟨by simp,?_,g.empty,g.still⟩
      intro w b
      rw [a] at b
      contradiction
    exact g.act _
  | move b a =>
    refine ⟨g.low,g.fromBank,g.empty,fun z h => ?_⟩
    exact (Quiet.take _ _ (some (!c.travel),a) (h.trans_le (highEnough c)).ne).trans (g.still _ h)

theorem dispatch (m : Mutation) (b : Bool) : Posted c (c.dispatch m b o) := by
  cases m <;> simp only [Copy.dispatch] <;> exact g.write _

theorem restful (a : Allocated s L) : quietPort (c.remember o) L := by
  cases L with
  | stack _ => exact g.empty
  | bank j =>
    let e : j < c.inner := (show j < 60 from a).trans_le (highEnough c)
    refine ⟨fun z w => e.ne.trans_eq (g.low _ w).symm,?_⟩
    exact (Quiet.act _ _ _ (by omega : j ≠ c.inner+1)).trans (g.still _ a)

theorem noMid (p : Ports s c) (w : ℕ) (dst : c.dst.place = .stack w) :
    o.put = none := by
  have b := p.source
  have z := p.sink
  rw [dst] at z
  have x := p.separate
  rw [dst] at x
  cases e : c.src.place with
  | bank j => exact g.fromBank j e
  | stack n =>
    rw [e] at x b
    exact (x (congrArg Place.stack ((show n = s.next.P from b).trans
      (show w = s.next.P from z).symm))).elim

end Posted

theorem initial (s : Level) (i : Ten.Input Card) (c : Copy) :
    Posted c (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) :=
  ⟨by simp [(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1],fun _ _ => (Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1,
    (Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).2,fun _ e => spared _ _ e⟩

def latchAt (c : Copy) (i : ℤ) : Letter → Option ℕ
  | none => none
  | some z =>
    if !c.finish i.toNat || z.target != i.toNat then none else some (c.targetIndex z)

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    {l : Leg} (r : Day v y n l)

include h reads a r

theorem intake (progress : l.tick ≠ 0) (run : l.route.src.start ≠ l.route.dst.start) :
    let c := l.route
    let old := stream v d x n c i
    ∃ o, Posted c o ∧ outgoing v d x i (atEnd s.next i n) y n =
        c.remember (c.receive i.toNat old o) := by
  dsimp only
  rw [jobEnd a r,transition h reads a r progress run]
  exact ⟨_,(initial _ _ _).dispatch _ _,rfl⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

