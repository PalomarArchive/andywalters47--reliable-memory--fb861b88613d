module

public import Gacs.Paper.Frontier.DuetLettersGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- The ordinary reader reconstructs the actual latent state under the
same two-pair exception that the burst-correcting packet accepts. -/
theorem Letters.stored (ink : Letters (g:=g) j o t dye scar) :
    Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h o t) = asleep j.s dye := by
  let A := Ribbon.receiver305 g
  let w := Nineteen.block j.s j.L j.h o t
  let z := asleep j.s dye
  have stable : z.2.1.kind ≠ .vac := by
    intro bad
    exact Kind.noConfusion (show Kind.latent = .vac from bad)
  have near : Nineteen.close (utilPacket A.frame j.n A.scale) w
      (scalarInput j.s A.degree z) := by
    let a := Header.read (checks j.s) (degree j.s A.degree) (RS.width (degree j.s A.degree))
      (Live.low Slot.util) (Live.high Slot.util) 0 (narrowRows (sites A.frame j.n w))
    change burst 2 2 a
      (Stripes.encode (degree j.s A.degree) (Header.identity (checks j.s) 1)
        (header_room j.s A.scale) (scalarInput j.s A.degree z))
    refine ⟨scar,fun i diff => ?_⟩
    by_contra miss
    apply diff
    apply Stripes.equal
    intro l
    have one : l = 0 := Subsingleton.elim _ _
    rw [one]
    funext k
    rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle,labels (s:=j.s) A.scale z]
    have on : Caller.offset j.s i k < j.s.Q := Scalar.inside (s:=j.s) A.scale i k
    have away : Twenty.outside scar i.val := fun h hit => miss ⟨h,hit⟩
    refine (readCell (P:=A.frame) (n:=j.n) A.scale w i k).trans ?_
    exact (Caller.link A.frame j.n w _ on _).trans (ink i away k)
  exact (letter_close (wires A.frame j.n A.scale (A.headerWidth j.n)).reader.tracks
    (g:=fun _ => emptyPacket j.s A.degree) near (dummy A.scale w)).trans
      (roundTrip A.scale (A.headerWidth j.n) z (fun bad => (stable bad).elim))

/-- The letter is shown in the color of the row, whatever color was printed. -/
theorem Letters.word (ink : Letters (g:=g) j o t dye scar) :
    content j.r.tracks (Nineteen.block j.s j.L j.h o t) =
      asleep j.s (j.r.tracks.hue (Nineteen.block j.s j.L j.h o t)) :=
  Cradle.shown (P:=(Ribbon.receiver305 g).frame) (n:=j.n) (ok:=(Ribbon.receiver305 g).scale)
    ((Ribbon.receiver305 g).headerWidth j.n) ink.stored

/-- A row with the raw letters of a print holds a word which is not vacant. -/
theorem Letters.there (ink : Letters (g:=g) j o t dye scar) :
    j.U.L.present (content j.r.tracks (Nineteen.block j.s j.L j.h o t)) := by
  intro bad
  exact Kind.noConfusion (show Kind.latent = .vac from
    (congrArg (fun z : Upper.Raw j.s _ => z.2.1.kind) ink.word).symm.trans bad)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

