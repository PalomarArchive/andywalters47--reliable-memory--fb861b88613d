module

public import Gacs.Paper.Uniform.LiveRack

/-! I → F. Four real branches of the §18 edge test. Every
direction and both signed end distances come from the same
masked pair that supplies the mail. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical Template.Eval Control
noncomputable section

def leg (j : Bool) (x : Sample) :=
  edge x.s (current x).head (side j x).head j ((looks (input x)).adjacent j)

def bare (j : Bool) (x : Sample) :=
  edge x.s (face x.seen.center.2 false) (face (x.seen.side j).2 false) j (x.seen.adjacent j)

theorem sensed (j : Bool) (x : Sample) :
    (side j x).head.addr = (x.seen.side j).2.core.val.addr.val ∧
    (side j x).head.live = decide (x.seen.side j).2.kind.live ∧
    (side j x).head.doomed = (x.seen.side j).2.core.val.doomed ∧
    (side j x).head.age = (x.seen.side j).2.core.val.age.val ∧
    (looks (input x)).adjacent j = x.seen.adjacent j := by
  simp only [side,looks,examine,face,old,Sample.seen]
  exact ⟨trivial,rfl,trivial,trivial,trivial⟩

theorem mirrors (j : Bool) (x : Sample) : leg j x.blur = bare j x := by
  obtain ⟨a,b,_,_,e⟩ := sensed j x.blur
  rw [leg,edge,a,b,e,seen x]
  rfl

def dist (i : Spot) (j : Bool) : Signed 65
    (fun x => ((site i x).addr.val - Live.endAddr x.s j) * dir j) := by
  let e : Signed 2 (fun x => Live.endAddr x.s j) := by
    cases j
    · exact Signed.lit 0
    exact (Signed.ofNat sizeQ).sub (Signed.lit 1)
  exact ((headIn i).addr.sub e.widen).mul (Signed.lit _)

def aligned (j : Bool) :
    Gate 68 (fun x => (site (some j) x).addr.val = (site none x).addr.val + dir j) :=
  Signed.eq (headIn (some j)).addr.widen ((headIn none).addr.add (Signed.lit _))

def check (j : Bool) (f : Edge → Bool) : Bit 84 (fun x => f (bare j x)) := by
  let a := dist none j
  let b := dist (some j) (!j)
  let c := Gate.and (a.eq (Signed.lit 0)) (b.eq (Signed.lit 0))
  let d := Gate.and ((Signed.lit 0).le a).widen
    (Gate.and ((Signed.lit 0).le b).widen (Gate.or (a.eq (Signed.lit 0)) (b.eq (Signed.lit 0))))
  let h := Bit.or (Bit.not (Bit.ofGate (livingAt none))) (Bit.not (Bit.ofGate (livingAt (some j))))
  let w := Bit.ite d (Bit.pure (f .extended)) (Bit.pure (f .absent))
  let sameEnd := Gate.and (adj j).yes.widen c
  let v := Bit.ite sameEnd.widen (Bit.pure (f .touching)) w
  let t := Bit.ite (aligned j).widen (Bit.pure (f .same)) v
  exact Num.rename (Bit.ite h.yes.widen (Bit.pure (f .absent)) t.widen)
    (by
      intro x
      simp only [bare,edge,apply_ite f]
      rfl)

def pick (m : ℕ) (j : Bool) (f : Edge → Bool) :
    Flag m 84 (fun x => f (leg j x)) :=
  Form.use ((check j f).rename (by intro x; dsimp only; rw [mirrors]))

end
end Gacs.Paper.Uniform.Live.Access


