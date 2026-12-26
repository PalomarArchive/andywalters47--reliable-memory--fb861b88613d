module

public import Gacs.Paper.Uniform.LiveSwitch
public import Gacs.Paper.Wide.Command

/-! I → F, local writer to symbolic lane decoder. The two
active branch tags have exactly the same wide data format.
The scalar order emitted by the raw controller fits and is
recovered at the real bus width. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty
open Strong (Word)

variable {t : Level} {k : ℕ} (cfg : Config) (i : Ten.Input (Cell t.next k))

theorem bound (b : Bus t) : order t cfg i < 2^b.orderBits := by
  unfold order
  dsimp only
  split
  · apply Nat.one_lt_two_pow
    unfold Bus.orderBits
    omega
  exact Bus.active_fits _ _ _ _ _ b

def expected (b : Bus t) (x : Word b.count) (o : Orders) : Command t b.count b.packet :=
  ⟨false,b.header (b.controlOf x) (b.utilityOf x),Orders.pick t o.put,Orders.pick t o.get,
    fun j => Orders.shift t (o.move j.val),
    fun j => (Orders.gate t (o.action j.val)).getD .identity⟩

theorem readback (b : Bus t) (x : Word b.count)
    (active : (switch cfg i).control.kind ≠ .vac)
    (bits : ∀ j, b.order x j = (order t cfg i).testBit j.val) :
    b.tag x false = updateBranch t.next (looks i).center.head ∧
    b.command x = expected b x (switch cfg i).effect.orders := by
  simp only [order,ite_eq_right active] at bits
  exact Bus.decoded_command _ _ _ _ _ bits

theorem same_head :
    Control.Follows (Fourteen.ports (Control.alphabet t.next) (ports i Cell.raw))
      (switch cfg i).control :=
  Control.with_result _ _

end Gacs.Paper.Uniform.Live
