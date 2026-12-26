module

public import Gacs.Paper.Uniform.LiveBinding

/-! I → F. The complete variable register store survives
the actual write. The Cpt/decision panel and all five boot
registers have their own locations. The next sample may
change either side, Rand and both adjacency flags. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access.Literal
open Nine Twelve Frontier Template
open scoped Classical Template.Eval Control
noncomputable section

private theorem unpack (x : Sample) (w : Local) (u v a z : ℕ)
    (t : a < 2^Store.size x.s)
    (e : z % (Table.radix Local * (Boot.base x * (Boot.base x * 2^Store.size x.s))) =
      Table.join w (Boot.pack x u v a) %
        (Table.radix Local * (Boot.base x * (Boot.base x * 2^Store.size x.s)))) :
    Table.high Local z / Boot.base x / Boot.base x % 2^Store.size x.s = a := by
  have h := congrArg (fun b => b / Table.radix Local) e
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h
  change Table.high Local z % _ = Table.high Local (Table.join w _) % _ at h
  rw [Table.last,Boot.pack] at h
  have g := congrArg (fun b => b / Boot.base x) h
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Boot.positive x),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Boot.positive x)),zero_add] at g
  have j := congrArg (fun b => b / Boot.base x) g
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Boot.positive x),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Boot.positive x)),zero_add,Nat.mod_eq_of_lt t] at j
  exact j

variable {p : Plan} {m : ℕ} (v : Literal p m) (copyBits : Eval.Adjunct Tips) (f : Boot.Suffix) (x : Sample)
  (g : Boot.Ports x) (shape : Shape m x) (clean : Table.clean x)
  (active : (Template.next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac) (space : utility x.s ≤ x.slots.utility)

include shape clean active old space in
theorem scalar_written :
    inner .center (Boot.observe (v.program copyBits f) x g) % 2^Store.size x.s = p.saved x.blur := by
  have h := Table.written (v.program copyBits f) x clean active old (ready x space)
  rw [pow_add,pow_add,pow_add,mul_assoc (2^Boot.width x)] at h
  let a := Boot.prepared copyBits f
  have w := unpack x (a.field x.blur) (Boot.now Local x.blur) (Boot.later Local x.blur)
    (v.scalar.value x.blur)
    (Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (Table.output (v.program copyBits f) x).2))
    (by rw [v.scalar.right x.blur shape]; exact p.small x.blur) h
  rw [v.scalar.right x.blur shape] at w
  exact w

end
end Gacs.Paper.Uniform.Live.Access.Literal
