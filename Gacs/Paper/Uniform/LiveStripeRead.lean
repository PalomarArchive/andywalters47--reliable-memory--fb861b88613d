module

public import Gacs.Paper.Uniform.LiveStripeZone

/-! §§19.3, 19.5. Joint payload packet read. The lower
array is indexed by true columns of that packet and actual bands.
Two arbitrary intervals of length 21 suffice for the acceptance
premise, even with correlated faults in every packet-bit plane. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}


variable {p c H : ℕ}

abbrev lanes (p c : ℕ) := 2*(p*c)
abbrev ArrayAt (c : ℕ) := ℕ → Band → Fin c → Bool

def dimension (j : Fin (lanes p c)) : Fin 2 × Fin p × Fin c :=
  let a := finProdFinEquiv.symm j
  (a.1,finProdFinEquiv.symm a.2)

def payloadPlace (enough : 8*p ≤ n) (c : ℕ) : Place n 4 (lanes p c) :=
  fun j => exchange (b:=(dimension j).2.1.val)
    (by have := (dimension j).2.1.isLt; omega)

def symbol (H : ℕ) (v : ArrayAt c) (i : ℕ) (j : Fin (lanes p c)) (k : ℕ) :=
  let a := dimension j
  let x := contact p H i a.2.1.val k (decide (a.1.val = 1))
  v x.1 x.2 a.2.2

def payload (p H n d : ℕ) (v : ArrayAt c) : Block (Row (lanes p c) d) (n+8) :=
  fun i => bundle fun j k => symbol H v i.val j k.val

theorem damage (b : 2 ≤ p) (enough : 8*p ≤ n)
    (w : width d = 54*p) (length : H = n*(54*p))
    (start : Fin 2 → ℕ) {v v' : ArrayAt c}
    (bad : ∀ k, k < 2*H → v k ≠ v' k → ∃ r, start r ≤ k ∧ k < start r + 21) :
    burst 2 2 (payload p H n d v) (payload p H n d v') := by
  apply pairs (H := H) b start
  intro i ne
  by_contra h
  apply ne
  apply equal
  intro j
  rw [payload,payload,stripe_bundle,stripe_bundle]
  funext k
  have fit : first p (i.val+1) ≤ H := by
    rw [length,← total p n enough]
    exact monotone b i.isLt
  let a := dimension j
  let z := contact p H i.val a.2.1.val k.val (decide (a.1.val = 1))
  have inside : touches p H i.val z.1 :=
    touches_contact b a.2.1.isLt (k.isLt.trans_eq w) fit _
  have q : v z.1 = v' z.1 := by
    by_contra fail
    obtain ⟨r,e,f⟩ := bad _ inside.1 fail
    exact h ⟨r,_,e,f,inside⟩
  exact congrFun (congrFun q z.2) a.2.2


end
end Gacs.Paper.RS.Stripes

