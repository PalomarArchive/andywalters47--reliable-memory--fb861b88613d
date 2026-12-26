module

public import Gacs.Paper.Frontier.CradleGoal

/-! §§14.8, 19.13, 19.5 and 20.3. Physical initialization of a first bank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Template Ribbon Height Start.LiftSlot
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1500000

open RS
variable {P : Tower} {n r : ℕ} {ok : Scale P.plan r}
  {w : Block (P.floor n).S (P.lev n).Q} {b : Bool}

/-- The visible bits outside two scars determine the entire represented letter.
A physical scar can cross at most one boundary between adjacent symbols. -/
theorem intact (h : label (P:=P) (n:=n) ok w b) :
    Nineteen.close (utilPacket P n ok) w
      (scalarInput (P.lev n) r (asleep (P.lev n) b)) := by
  obtain ⟨base,hit⟩ := h
  let s := P.lev n
  let W := RS.width (degree s r)
  have eq : W = 54*s.P := Height.width s ok
  have w21 : 21 ≤ W := by
    have := Height.few s
    omega
  let z := asleep s b
  let a := Header.read (checks s) (degree s r) (RS.width (degree s r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (narrowRows (sites P n w))
  change burst 2 2 a
    (Stripes.encode (degree s r) (Header.identity (checks s) 1)
       (header_room s ok) (scalarInput s r z))
  refine ⟨fun t => base t/W,fun i diff => ?_⟩
  by_contra miss
  apply diff
  apply Stripes.equal
  intro j
  have one : j = 0 := Subsingleton.elim _ _
  rw [one]
  funext k
  rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle,labels (s:=s) ok z]
  refine (readCell ok w i k).trans ?_
  by_contra ne
  obtain ⟨t,lo,hi⟩ := hit i k ne
  change  base t ≤ 54*s.P*i.val+k.val at lo
  change  54*s.P*i.val+k.val < base t+21 at hi
  rw [← eq] at lo hi
  exact miss ⟨t,one_pair w21 k.isLt lo hi⟩

/-- The stored bits do not depend on the color of the row. -/
theorem stored (room : Ribbon.Room (P.lev n) r) (h : label (P:=P) (n:=n) ok w b) :
    letter (wires P n ok room).reader.tracks w = asleep (P.lev n) b := by
  let z := asleep (P.lev n) b
  have clean : z.2.1.kind ≠ .vac := by
    intro e
    exact Kind.noConfusion (show Kind.latent = .vac from e)
  exact (letter_close (wires P n ok room).reader.tracks
    (g:=fun _ => emptyPacket (P.lev n) r) (intact h) (dummy ok w)).trans
      (roundTrip ok room z (fun bad => (clean bad).elim))

/-- A start-up letter shows the color of the cells which carry it. -/
theorem shown (room : Ribbon.Room (P.lev n) r) {c : Bool}
    (h : letter (wires P n ok room).reader.tracks w = asleep (P.lev n) c) :
    content (wires P n ok room).reader.tracks w =
      asleep (P.lev n) ((wires P n ok room).reader.tracks.hue w) := by
  have dyed (d : Bool) : Upper.stain d (asleep (P.lev n) c) = asleep (P.lev n) d :=
    Upper.stain_live (fun bad => Kind.noConfusion (show Kind.latent = .vac from bad))
  exact (congrArg (Upper.stain _) h).trans (dyed _)

theorem word (room : Ribbon.Room (P.lev n) r) (h : label (P:=P) (n:=n) ok w b) :
    content (wires P n ok room).reader.tracks w =
      asleep (P.lev n) ((wires P n ok room).reader.tracks.hue w) := shown room (stored room h)

theorem foundWord (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) x t b
    (h : signedAt g j x t b) :
    content j.r.tracks (Nineteen.block j.s j.L j.h x t) =
      asleep j.s (j.r.tracks.hue (Nineteen.block j.s j.L j.h x t)) :=
  word (P:=(Ribbon.receiver305 g).frame) (n:=j.n) ((Ribbon.receiver305 g).headerWidth j.n) h

theorem read : ReadGoal := by
  refine ⟨?_,?_,foundWord⟩
  · intro src g j init seen run x t hit cap
    obtain ⟨b,w⟩ := src g j init seen run x t hit cap
    exact ⟨_,congrArg (fun y : j.U.S => y.2.1) (foundWord g j x t b w)⟩
  intro src g j e
  obtain ⟨b,w⟩ := src g j e
  have q := e.hit.2.2.2.trans (foundWord g j e.x e.v b w)
  unfold Newborn.Impression
  rw [q]
  rfl

end
end Gacs.Paper.Frontier.Cradle
