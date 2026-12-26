module

public import Gacs.Paper.Frontier.DepositDatum
public import Gacs.Paper.Codec.Encode

/-! The §19.1 code actually used by the physical reader distributes
over the XOR at every information and check position. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height RS
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000

theorem systematic {n t d : ℕ} (room : n+2*t+1 ≤ 2^RS.width d)
    (u v : Fin n → Wire.Row d) (i : Fin (n+2*t)) :
    (binaryCode d room).encode (fun j => Wire.plus (u j) (v j)) i =
    Wire.plus ((binaryCode d room).encode u i) ((binaryCode d room).encode v i) := by
  rw [← Wire.encode_exact room, ← Wire.encode_exact room, ← Wire.encode_exact room]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Wire.encode,Fin.append_left]
  simp only [Wire.encode,Fin.append_right]
  apply Wire.injective d
  rw [Wire.value_plus]
  have h := fun w => congrFun (Wire.checks_exact room w) j
  simp only [Function.comp_apply] at h
  rw [h,h,h,parity_column,parity_column,parity_column]
  simp only [Function.comp_apply, Wire.value_plus, add_mul, Finset.sum_add_distrib, neg_add]

theorem stripeSum {n t d b : ℕ} {E : Stripes.Place n t b}
    {room : n+2*t+1 ≤ 2^RS.width d} (u v : Block (Stripes.Row b d) n)
    (i : Fin (n+2*t)) (bit : Fin (b*RS.width d)) :
    (Stripes.code d E room).encode (fun j k => u j k ^^ v j k) i bit =
      ((Stripes.code d E room).encode u i bit ^^ (Stripes.code d E room).encode v i bit) := by
  simp only [Stripes.code,Stripes.encode,Stripes.parallel,Stripes.bundle]
  exact congrFun (systematic room (Stripes.split u _) (Stripes.split v _) _) _

#print axioms stripeSum

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
