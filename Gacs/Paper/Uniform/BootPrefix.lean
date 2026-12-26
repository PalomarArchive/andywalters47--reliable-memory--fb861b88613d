module

public import Gacs.Paper.Uniform.BootRun

/-! I → Upper.correct. The added Param step leaves control,
the low scalar fields and packet orders untouched. Its query
does not see adjacency or hidden inputs. An erasure always
disables every added instruction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable (w : Rows) (x : Sample)

theorem outside (i : Fin x.q) (h : i.val < mark x 3 ∨ x.trailer ≤ i.val) :
    out w x i = w.out x i := by
  have := chain x
  rw [executed]
  split
  · simp only [posted,Rows.fill]
    iterate 4 rw [outside_write _ _ _ _ _ (by omega)]
  rfl

theorem body_control : (x.slots.bus x.bottom).controlOf (out w x) =
    (x.slots.bus x.bottom).controlOf (w.out x) := by
  funext i
  apply outside
  exact .inl (i.isLt.trans_le (chain x).1)

theorem body_low (i : Fin x.slots.utility) (h : i.val < available x) :
    (x.slots.bus x.bottom).utilityOf (out w x) i = (w.aux x).testBit i.val := by
  rw [← w.utility x]
  apply outside
  exact .inl (Nat.add_lt_add_left h (Binary.width x.s))

theorem dormant (e : (next x).kind = .vac) : out w x = w.out x := by
  have g : ¬live x := by
    intro h
    have a := Control.with_result x.old x.old.center.2.result
    have k := a.remains h
    rw [Control.put_kind] at k
    exact k e
  exact (executed w x).trans (ite_eq_right g)

theorem extract {s : Level} (b : Bus s) (v : Word b.count) (j k : ℕ) (h : k ≤ b.utility) :
    bits v (b.control+j) (b.control+k) = bits (b.utilityOf v) j k := by
  have t : b.control+k ≤ b.count := by unfold Bus.count; omega
  apply List.ext_getElem
  · rw [slice_size _ _ _ t,slice_size _ _ _ h]
    omega
  intro i g u
  rw [slice_size _ _ _ t] at g
  rw [slice_size _ _ _ h] at u
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,slice_bit _ _ _ t _ g,
    ← List.getElem?_eq_getElem,slice_bit _ _ _ h _ u]
  simp only [Bus.utilityOf,Fin.natAdd,Fin.castAdd,add_assoc]
  rfl

theorem from_load {s : Level} (b : Bus s) (d : Word b.control)
    (u : Word b.aux) (r : Bool) (a : Bool → Bool) :
    b.utilityOf (b.load d u r a) = b.utilityOfAux u := by
  funext i
  simp only [Bus.utilityOf,Bus.load,Bus.fields,Bus.tail,Fin.append_left,Fin.append_right]

theorem old :
    cursor x = asNat (bits ((x.slots.bus x.bottom).utilityOfAux x.data.center.2.2)
      (cutoff x 3) (cutoff x 2)) := by
  let b := x.slots.bus x.bottom
  change asNat (bits x.triple.2.1 (b.control+cutoff x 3) (b.control+cutoff x 2)) = _
  have h : cutoff x 2 ≤ b.utility := Nat.sub_le _ _
  rw [extract b x.triple.2.1 (cutoff x 3) (cutoff x 2) h]
  exact congrArg (fun v => asNat (bits v (cutoff x 3) (cutoff x 2)))
    (from_load b (Binary.code x.data.center.2.1) x.data.center.2.2 x.data.center.1 x.data.adjacent)

theorem blurred (h : w.out x.blur = w.out x) : out w x.blur = out w x := by
  have c : cursor x.blur = cursor x := (old x.blur).trans (old x).symm
  have r : reply w x.blur = reply w x := by rw [reply,reply,c]
  rw [executed,executed]
  unfold posted
  rw [r,h]
  rfl

end
end Gacs.Paper.Uniform.Template.Boot
