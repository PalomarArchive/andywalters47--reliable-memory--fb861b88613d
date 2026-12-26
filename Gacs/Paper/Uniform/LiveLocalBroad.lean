module

public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalReserve
public import Gacs.Paper.Uniform.LiveMailWide

/-! §18.5. Extract the Copy row from the actual call during
Process. Include pending coding work in the same row. Need
only that the codec spares the two inner pairs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


private theorem displayed (o : Orders) (f : Bool → Bool) (a : ∀ j, f j = true) :
    visible o f = o := by
  have unit (r : Ref) : absent f r = false := by unfold absent; cases r.1 <;> simp [a]
  have direct (b : Act) : screen f b = b := by
    cases b <;> simp [screen,copyShown,andShown,unit]
  have l : (fun i => (o.move i).filter (fun q => f q.1)) = o.move := by
    funext i
    cases e : o.move i <;> simp [a]
  have r : (fun i => if (o.move i).any (fun q => !f q.1) then Act.fill false
      else screen f (o.action i)) = o.action := by
    funext i
    cases e : o.move i <;> simp [a,direct]
  exact congrArg₂ (fun g h => Orders.mk o.put o.get g h) l r


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)

include h reads a q u md

theorem band :
    let z := (d.site v x t i).blur
    let job := issuedAt v y i n
    Access.endingOps p z = (carrying s.next (d.oldInput v x t i) job.leg
      (job.assign (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}))
      (decide (t = atEnd s.next i n))).2 := by
  let z := (d.site v x t i).blur
  have l := face_now (root:=root) h a q u
  have live : (current z).head.member = true := l.2.2.2
  have now : (current z).head.age = n := l.1
  have w : Access.cut z = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro e
    have y : (current z).head.age = s.next.U-1 := e.1.1
    rw [now] at y
    have := lengths _ q
    omega
  have c : (clock z.s n).closing = false := by
    change decide (n+1 = s.next.process) = false
    have g := q.1
    exact decide_eq_false (by omega)
  have g : Access.job p z = issuedAt v y i n := issued h reads a q u
  have b : Access.adv z = decide (t = atEnd s.next i n) := power h root a q u
  have closed : Access.initialOps p.mode z = Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {} := by
    rw [md]; exact Access.initial_late (by rw [now]; exact (lengths s.next q).1)
  dsimp only
  change Access.endingOps p z = _
  simp only [Access.endingOps,Access.carry,Access.selected,Access.assigned,g,w,closed,
    hold,c,live,now,b,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

include dry in
theorem broad :
    let z := (d.site v x t i).blur
    let job := issuedAt v y i n
    let row := ((job.pending.map p.codec).getD {}).wide
    (p.call z).effect.orders = merge (carrying s.next (d.oldInput v x t i) job.leg
      (job.assign (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}))
      (decide (t = atEnd s.next i n))).2 row ∧ Bare row := by
  let z := (d.site v x t i).blur
  have e : Access.wideOps p z = (((issuedAt v y i n).pending.map p.codec).getD {}).wide := by
    rw [Access.wideOps,Access.codecRows,Access.pending,show Access.job p z = _ from issued h reads a q u]
  dsimp only
  constructor
  case right =>
    cases (issuedAt v y i n).pending with
    | none => exact ⟨rfl,fun _ _ => rfl⟩
    | some t => exact dry t
  change (p.call z).effect.orders = _
  have f : ∀ k, Access.sees z k = true := by
    intro k
    have c := (h.sound t (by have := u.time a (by have := lengths s.next q;omega);omega) (u.late q)).clock
    change ((d.oldInput v x t i).side k).head.live = true
    rw [peerHead c]
    change decide ((d.site v x t (i+sign k)).data.center.2.1.kind.live) = true
    rw [Seed.member c]
    decide
  rw [Access.orders,e,displayed _ _ f]
  exact congrArg (fun o => merge o _) (band h reads a q u md)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
