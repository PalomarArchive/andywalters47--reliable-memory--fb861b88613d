module

public import Gacs.Paper.Uniform.LiveTransit

/-! I → 19.5. A decoded narrow argument consists exactly
of D, utility and Rand in that order. The two adjacency
bits belong only to the center argument. The rest of
each incoming order space is zero by Upper.load. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Frontier Template
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level} {a : Upper.Sizes}

def narrow (z : Upper.Raw s a) : Word (Binary.width s.next+a.utility+1) :=
  let b := a.bus s
  Fin.append (Fin.append (Binary.code z.2.1) (b.utilityOfAux z.2.2))
    (fun _ : Fin 1 => z.1)

theorem onBus (z : Upper.Raw s a) (adj : Bool → Bool) (i : Fin (Upper.total s a)) :
    let p := Binary.width s.next+a.utility
    Upper.load s a z adj i =
      if i.val ≤ p then Upper.readBit (narrow z) i.val
      else if i.val = p+1 then adj false
      else if i.val = p+2 then adj true
      else false := by
  intro p
  let b := a.bus s
  change Fin (p + b.tail) at i
  refine Fin.addCases (m := p) (n := b.tail) (fun j => ?_) (fun j => ?_) i
  · have u : j.val ≤ p := j.isLt.le
    rw [Fin.val_castAdd,ite_eq_left u,Upper.readBit,dite_eq_left (by
      change j.val < p+1; omega)]
    change _ = narrow z (Fin.castAdd 1 j)
    simp only [Upper.load,Bus.load,Bus.fields,narrow]
    erw [Fin.append_left,Fin.append_left]
    rfl
  rw [Fin.val_natAdd]
  change Fin (3+b.orderBits) at j
  refine Fin.addCases (m := 3) (n := b.orderBits) (fun k => ?_) (fun k => ?_) j
  · rw [Fin.val_castAdd]
    fin_cases k
    · change _ = if p+0 ≤ p then Upper.readBit _ (p+0) else _
      rw [ite_eq_left (by omega),Upper.readBit,dite_eq_left (by
        change p+0 < p+1; omega)]
      change _ = narrow z (Fin.natAdd p (0 : Fin 1))
      simp only [Upper.load,Bus.load,Bus.fields,narrow]
      erw [Fin.append_right,Fin.append_left,Fin.append_right]
      rfl
    · simp only [Upper.load,Bus.load,Bus.fields]
      erw [Fin.append_right,Fin.append_left]
      simp; rfl
    simp only [Upper.load,Bus.load,Bus.fields]
    erw [Fin.append_right,Fin.append_left]
    simp; rfl
  rw [Fin.val_natAdd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [Upper.load,Bus.load,Bus.fields]
  erw [Fin.append_right,Fin.append_right]

end
end Gacs.Paper.Uniform.Live.Desk
