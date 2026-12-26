module

public import Gacs.Paper.Frontier.ReceiptForward

/-! §18.1. A synchronized age tag and utility tag have exactly the same route, including Move, Post, acknowledgment, and aperture. Equal tags need not be fresh. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post

def tied (d l : Bool) (m : Memory) := m.rack (!d) l .age = m.rack (!d) l .util
def takes (s : Level) (v : Ten.Input View) (d l : Bool) :=
  ∀ ⦃m⦄, pathFrom s v d l m → tied d m (v.side d).old
def checks (s : Level) (v : Ten.Input View) (d l : Bool) :=
  ∀ ⦃m⦄, pathFrom s v (!d) (!l) m → tied d (!m) (v.side (!d)).old

variable {s : Level} {v : Ten.Input View} {d l : Bool}

theorem backTag (h : takes s v d l) :
    incoming s (Live.ports v View.card) (!d) l .age =
    incoming s (Live.ports v View.card) (!d) l .util := by
  unfold Live.incoming
  simp only [Live.ports,View.card,Bool.not_not,Bool.false_eq_true,ite_false]
  cases p : Live.path (Live.edge s v.center.head (v.side d).head d (v.adjacent d)) true l with
  | none => rfl
  | some m =>
    have eq := h p
    unfold tied at eq
    dsimp only
    rw [eq]; rfl

theorem reverseLane {e : Live.Edge} {m : Bool} (p : Live.path e false l = some m) :
    Live.path e true (!l) = some (!m) := by
  cases e <;> cases l <;> cases m <;> first | contradiction | rfl

theorem aheadTag (h : checks s v d l) :
    Live.forward s (Live.ports v View.card) (!d) l .age =
    Live.forward s (Live.ports v View.card) (!d) l .util := by
  unfold Live.forward
  simp only [Live.ports,View.card]
  cases p : Live.path (Live.edge s v.center.head (v.side (!d)).head (!d) (v.adjacent (!d))) false l with
  | none => rfl
  | some m =>
    have eq := h (reverseLane p)
    rw [Bool.not_not] at eq
    exact eq

theorem parts (h : takes s v d true) : twin s v d := by
  let c := Live.ports v View.card
  have eq : Live.addressed s .guarded c (!d) .age = Live.addressed s .guarded c (!d) .util := by
    unfold Live.addressed
    simp only [show (Reading.guarded == .literal) = false by rfl]
    rw [show incoming s c (!d) true .age = _ from backTag h]
  change ((Live.addressed s .guarded c (!d) .age).map (fun a => a.1.posted)).isSome = true →
    ((Live.addressed s .guarded c (!d) .util).map Prod.snd).isSome = true
  rw [eq]
  simp

theorem tagStep (x : tied d l v.center.old) (h : takes s v d l) (y : checks s v d l) :
    Live.sent s .guarded (Live.ports v View.card) (!d) l .age =
    Live.sent s .guarded (Live.ports v View.card) (!d) l .util := by
  let c := Live.ports v View.card
  have old : c.center.mail (!d) l .age = c.center.mail (!d) l .util := x
  have fwd : Live.forward s c (!d) l .age = Live.forward s c (!d) l .util := aheadTag y
  have back : Live.incoming s c (!d) l .age = Live.incoming s c (!d) l .util := backTag h
  have ack (m : Live.Stamp) : Live.ack s c (!d) l .age m = Live.ack s c (!d) l .util m := by
    unfold Live.ack
    rw [fwd]
  have move : Live.move s .guarded c (!d) l .age = Live.move s .guarded c (!d) l .util := by
    simp only [Live.move,Live.nextReceipt,Live.oldReceipt,old,fwd,back,ack]
    rfl
  cases l
  · have post : Live.post s .guarded c (!d) .age = Live.post s .guarded c (!d) .util := by
      simp only [Live.post,Live.turnFree,Live.reserveHead,Live.nextReceipt,old,fwd,back,ack]
      rfl
    change ((Live.post s .guarded c (!d) .age).getD (Live.move s .guarded c (!d) false .age)).replace (c.center.mail (!d) false .age) = _
    rw [post,move,old]
    rfl
  change (Live.move s .guarded c (!d) true .age).replace (c.center.mail (!d) true .age) = _
  rw [move,old]
  rfl

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

