module

public import Gacs.Paper.Time19.ClearGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open Gacs.Paper.Uniform Ribbon Live.Parity.Height
open WorkBand Stage Stage.Pending
open scoped Classical ENNReal
noncomputable section

theorem restore {s : Level} {r : ℕ} (room : Room s r) (z : Upper.Raw s (Solo s)) :
    putRand room z.1 (scalarInput s r z) = scalarInput s r z := by
  let k := Fin.castLE room (Fin.natAdd (Binary.width s.next+(Solo s).utility) 0)
  have head : point (scalarInput s r z) k = z.1 := by
    change LetterRead.draw s (Solo s) (front room (scalarInput s r z)) = z.1
    rw [recover,LetterRead.draw,Live.Desk.narrow,Fin.append_right]
  unfold putRand
  change pins (fun i => if i = k then z.1 else point (scalarInput s r z) i) =
    pins (fun i => Upper.readBit (Live.Desk.narrow z) i.val)
  apply congrArg pins
  funext i
  have hi : point (scalarInput s r z) i = Upper.readBit (Live.Desk.narrow z) i.val :=
    point_pins _ _
  rw [←hi]
  split
  · subst i
    exact head.symm
  rfl

variable (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) {hi : Time}

theorem appears (z : j.U.S)
    (eq : z.1 = replay g e hi)
    (code : Ribbon.encoded (p:=(Ribbon.receiver305 g).frame) (n:=j.n)
      (Ribbon.receiver305 g).scale (block j.s j.L j.h e.x e.v) z) : Printed g e hi := by
  let a := Ribbon.receiver305 g
  refine ⟨scalarInput j.s a.degree z,?_⟩
  rw [←eq]
  change Nineteen.close (utilPacket a.frame j.n a.scale) _
    (putRand (a.headerWidth j.n) z.1 (scalarInput j.s a.degree z))
  erw [restore (a.headerWidth j.n) z,Nineteen.close,show _ = _ from code]
  exact ⟨fun _ => 0,fun _ hit => (hit rfl).elim⟩

end
end Gacs.Paper.Frontier.Time19
