module

public import Gacs.Paper.Uniform.LiveProduct
public import Gacs.Paper.Codec.Encode

/-! §19.1. The systematic code distributes over the bitwise xor, at every
information and check position: for the executable encoder, for the binary
code and for the striped code. The code word of zero is zero. -/

@[expose] public section

namespace Gacs.Paper.RS
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {n t d b : ℕ}

namespace Wire

theorem checksSum (room : n+2*t+1 ≤ 2^RS.width d) (u v : Fin n → Row d) (j : Fin (2*t)) :
    checks t (fun i => plus (u i) (v i)) j = plus (checks t u j) (checks t v j) := by
  apply injective d
  rw [value_plus]
  have h := fun w => congrFun (checks_exact room w) j
  simp only [Function.comp_apply] at h
  rw [h,h,h,parity_column,parity_column,parity_column]
  simp only [Function.comp_apply,value_plus,add_mul,Finset.sum_add_distrib,neg_add]

theorem encodeSum (room : n+2*t+1 ≤ 2^RS.width d) (u v : Fin n → Row d) :
    encode t (fun i => plus (u i) (v i)) = fun i => plus (encode t u i) (encode t v i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [encode,Fin.append_left]
  simp only [encode,Fin.append_right]
  exact checksSum room u v j

end Wire

theorem binarySum (room : n+2*t+1 ≤ 2^RS.width d) (u v : Fin n → Wire.Row d) :
    (binaryCode d room).encode (fun j => Wire.plus (u j) (v j)) =
      fun i => Wire.plus ((binaryCode d room).encode u i) ((binaryCode d room).encode v i) := by
  rw [← Wire.encode_exact room,← Wire.encode_exact room,← Wire.encode_exact room]
  exact Wire.encodeSum room u v

/-- The form used by `response`: Boolean xor at every symbol and bit. -/
theorem binaryXor (room : n+2*t+1 ≤ 2^RS.width d) (u v : Fin n → Wire.Row d)
    (i : Fin (n+2*t)) (k : Fin (RS.width d)) :
    (binaryCode d room).encode (fun j l => u j l ^^ v j l) i k =
      ((binaryCode d room).encode u i k ^^ (binaryCode d room).encode v i k) :=
  congrFun (congrFun (binarySum room u v) i) k

theorem binaryZero (room : n+2*t+1 ≤ 2^RS.width d) (i : Fin (n+2*t)) (k : Fin (RS.width d)) :
    (binaryCode d room).encode (fun _ _ => false) i k = false := by
  have e := binaryXor room (fun _ _ => false) (fun _ _ => false) i k
  simp only [Bool.xor_self] at e
  exact e

theorem stripeXor {E : Stripes.Place n t b} {room : n+2*t+1 ≤ 2^RS.width d}
    (u v : Block (Stripes.Row b d) n) (i : Fin (n+2*t)) (bit : Fin (b*RS.width d)) :
    (Stripes.code d E room).encode (fun j k => u j k ^^ v j k) i bit =
      ((Stripes.code d E room).encode u i bit ^^ (Stripes.code d E room).encode v i bit) := by
  simp only [Stripes.code,Stripes.encode,Stripes.parallel,Stripes.bundle]
  exact congrFun (congrFun (binarySum room (Stripes.split u _) (Stripes.split v _)) _) _

theorem stripeZero {E : Stripes.Place n t b} {room : n+2*t+1 ≤ 2^RS.width d}
    (i : Fin (n+2*t)) (bit : Fin (b*RS.width d)) :
    (Stripes.code d E room).encode (fun _ _ => false) i bit = false := by
  have e := stripeXor (E:=E) (room:=room) (fun _ _ => false) (fun _ _ => false) i bit
  simp only [Bool.xor_self] at e
  exact e

#print axioms Wire.encodeSum
#print axioms binaryXor
#print axioms binaryZero
#print axioms stripeXor
#print axioms stripeZero

end
end Gacs.Paper.RS
