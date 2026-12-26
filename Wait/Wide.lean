module

public import Wait.Reread

/-! CLAUDE_1, 22 December 2026. §§19.12, 20.2. The repeated read is already excluded when the held word is
right away from two pairs of whole symbols. The lab's `FromHold` spares only two runs of 21 columns;
a strike that is healed can spoil every column of the symbols it touched. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Twelve Nineteen Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Parity.Height RS
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- A word in Hold at the columns of every symbol outside two pairs, carried from there to `t`. -/
def WideHold (x : ℤ) (t : Time) (z : j.U.S) : Prop :=
  ∃ scar : Fin 2 → ℕ, ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s a.degree,
    let y := Nineteen.place j.s x (offset j.s f k)
    ∃ u, Protected a j y u t ∧ j.s.growing ≤ (j.cell (j.h y u)).2.core.val.age.val ∧
      (bank a.frame j.n (j.h y u)).narrow (Slot.box Slot.hold (Scalar.rail j.s f)) =
        Ribbon.symbols j.s a.scale z f k

theorem wide_close {x : ℤ} {t : Time} {z : j.U.S} (h : Nineteen.captures j.r j.h x t)
    (source : WideHold a j x t z) :
    Nineteen.close (Ribbon.utilPacket a.frame j.n a.scale) (Nineteen.block j.s j.L j.h x t)
      (Ribbon.scalarInput j.s a.degree z) := by
  obtain ⟨scar,supplied⟩ := source
  let s := j.s
  let P := a.frame
  let w := Nineteen.block j.s j.L j.h x t
  let l := Header.read (checks s) (degree s a.degree) (RS.width (degree s a.degree))
    (Live.low Slot.util) (Live.high Slot.util) 0 (Ribbon.narrowRows (Ribbon.sites P j.n w))
  let b := Ribbon.scalarInput s a.degree z
  change burst 2 2 l (Stripes.encode (degree s a.degree) (Header.identity (checks s) 1) (header_room s a.scale) b)
  refine ⟨scar,fun f diff => ?_⟩
  by_contra miss
  apply diff
  apply Stripes.equal
  intro i
  have one : i = 0 := Subsingleton.elim _ _
  rw [one]
  funext k
  rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle]
  have e := Ribbon.labels (s:=s) a.scale z
  change Stripes.split b 0 = _ at e
  rw [e]
  apply (Ribbon.readCell (P:=P) (n:=j.n) a.scale w f k).trans
  obtain ⟨u,keep,late,eq⟩ := supplied f (fun i h => miss ⟨i,h⟩) k
  have inside : offset j.s f k < j.s.Q := Scalar.inside (s:=j.s) a.scale f k
  exact (link a.frame j.n w _ inside _).trans
    ((deliverHold a j keep late (young a j h inside) (Scalar.rail j.s f)).trans eq)

/-- The lab's `different`, from closeness of the packet alone. -/
theorem close_different {P : Tower} {n r : ℕ} (ok : Scale P.plan r) (room : Ribbon.Room (P.lev n) r)
    (w : Block (P.floor n).S (P.lev n).Q) (x z : (P.floor (n+1)).S)
    (mark : Changed x.2.1 z.2.1)
    (near : Nineteen.close (Ribbon.utilPacket P n ok) w (Ribbon.scalarInput (P.lev n) r z)) :
    content (Ribbon.wires P n ok room).reader.tracks w ≠ x := by
  have eq := letter_close (Ribbon.wires P n ok room).reader.tracks
    (g:=fun _ => Ribbon.emptyPacket (P.lev n) r) near (Ribbon.dummy ok w)
  have word : letter (Ribbon.wires P n ok room).reader.tracks w =
      LetterRead.raw (P.lev n) (P.slots n) (Desk.narrow z) (Upper.project (P.lev n) (P.slots n) z.2).2 := by
    rw [eq,Ribbon.pack_eq]
    erw [Ribbon.recover room z]
    rw [WidthZero.unique (s:=P.lev n) (Upper.project (P.lev n) (P.slots n) z.2).2]
    rfl
  exact fun same => paintedRaw (P.lev n) (P.slots n) x z mark _ word _ same

/-- A repeated read cannot follow a wide held word whose tick or death mark moved. -/
theorem wide_failed (e : j.Pending) {u w t : Time} (dup : e.Duplicate u w t) {z : j.U.S}
    (mark : Changed (e.readAt u).2.1 z.2.1) : ¬WideHold a j e.y t z := fun h =>
  close_different (P:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
    (Nineteen.block j.s j.L j.h e.y t) (e.readAt u) z mark
    (wide_close a j dup.fresh h) dup.same.symm

end
end Gacs.Paper.Frontier.Caller

#print axioms Gacs.Paper.Frontier.Caller.wide_failed
