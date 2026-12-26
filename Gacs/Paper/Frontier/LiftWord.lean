module

public import Gacs.Paper.Frontier.LiftDigits
public import Gacs.Paper.Frontier.RecoverEncode
public import Gacs.Paper.Frontier.EarlyRead

/-! §§19.13, 19.5. A germ needs no pre-existing upper scratch.
Pad the packed latent digits with zeros. The resulting header
sets the decoded color and arms all the early-birth tests. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000

def asleep (s : Level) (b : Bool) : Upper.Raw s (Solo s) :=
  (false,(Control.Natal.print s.next b),fun _ => false)

private theorem tail {n : ℕ} (v : Word n) (m k : ℕ) :
    Upper.readBit (Fin.append v (fun _ : Fin m => false)) k = Upper.readBit v k := by
  by_cases h : k < n
  · rw [Upper.readBit,dite_eq_left (by omega : k < n+m),Upper.readBit,dite_eq_left h]
    exact Fin.append_left v (fun _ : Fin m => false) ⟨k,h⟩
  rw [Upper.readBit,Upper.readBit,dite_eq_right h]
  split
  · have u : k-n < m := by omega
    have e : (⟨k,by omega⟩ : Fin (n+m)) = Fin.natAdd n (⟨k-n,u⟩ : Fin m) :=
      Fin.ext (by rw [Fin.val_natAdd];dsimp only;omega)
    rw [e,Fin.append_right]
  rfl

theorem below (s : Level) (b : Bool) (i : ℕ) :
    Upper.readBit (Desk.narrow (s:=s) (a:=Solo s) (asleep s b)) i =
      LiftDigits.bit s.next i b := by
  let x := Binary.code (Control.Natal.print s.next b)
  exact (tail (Fin.append x (fun _ : Fin (Solo s).utility => false)) 1 i).trans
    (tail x _ i)

theorem ready (room : Room s r) :
    armed s.next (Start.header (scalarInput s r (asleep s b)) room) := by
  have h : Start.header (scalarInput s r (asleep s b)) room = Binary.code (Control.Natal.print s.next b) := by
    rw [Start.header,Ribbon.recover]
    funext k
    simp only [LetterRead.ctl,Desk.narrow,Fin.append_left]
    erw [Fin.append_left]
    rfl
  rw [h]
  let z := Control.Natal.print s.next b
  exact ⟨fun i => Template.Eval.rank_bit z i,
    death z,fun j g => by
      have k := waitBit z j g
      change Template.Eval.bears (Binary.code z) (atLocal s.next (waitIndex j g)) (Gap15.growDelay.testBit 28) at k
      exact (show Gap15.growDelay.testBit 28 = true by decide) ▸ k⟩

end
end Gacs.Paper.Frontier.Start.LiftSlot
