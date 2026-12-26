module

public import Gacs.Paper.Uniform.LiveLocalGeometry

/-! §18.5. Every actual local post, including a repeated
one, names a slice of the source and its exact destination.
This bounds every serialized stamp without a time assumption. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

theorem identify (h : Direct Q c) (start : c.start n = true) (small : t < c.src.place.w) :
    ∃ d < c.length, c.make n t = mark c d ∧ (mark c d).origin = n := by
  let S := c.src.place.w
  let j := (n-c.src.start)*S+t
  have lim : n-c.src.start+1 ≤ c.length/S := by
    have z := of_decide_eq_true start
    unfold Copy.out at z
    unfold S
    omega
  have cap := Nat.mul_le_mul_right S lim
  rw [Nat.div_mul_cancel h.left.divides,Nat.add_mul,Nat.one_mul] at cap
  have p : j < c.length := by unfold j;change t < S at small;omega
  have q : raw c.src j = n := by
    have z := of_decide_eq_true start
    change c.src.start + ((n-c.src.start)*S+t)/S = n
    have pos : 0 < S := h.left.pos
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt small]
    omega
  refine ⟨piece c j,piece_lt p,?_,?_⟩
  · unfold mark
    rw [piece_swap p,q]
    rfl
  unfold mark
  rw [piece_swap p,q]

theorem posted (h : Direct Q c) (old f : Letter) {z : Stamp}
    (e : c.post n old f = some (.post z)) :
    ∃ d < c.length, z = mark c d ∧ (mark c d).origin = n := by
  unfold Copy.post at e
  split at e
  · contradiction
  next g =>
    have start : c.start n = true := by simpa using g
    have pos := h.left.pos
    cases old with
    | none =>
      dsimp only at e
      split at e
      · cases e
        apply identify h start
        unfold Copy.top;split <;> omega
      contradiction
    | some b =>
      dsimp only at e
      split at e
      · contradiction
      split at e
      next d =>
        cases e
        apply identify h start
        have bnd : c.sourceIndex b < c.src.place.w := Nat.mod_lt _ pos
        rw [bne_iff_ne] at d
        unfold Copy.bottom at d
        split_ifs at d ⊢ <;> omega
      split at e <;> simp at e

theorem comesFrom (h : Direct Q c) (i : ℤ) (r : ℤ → Letter) {z : Stamp}
    (e : decideMove c i r = .post z) :
    ∃ d < c.length, z = mark c d ∧ (mark c d).origin = i.toNat := by
  apply posted h (r i) (r (i+sign c.travel))
  unfold decideMove at e
  dsimp only at e
  cases m : c.post i.toNat (r i) (r (i+sign c.travel)) with
  | some g =>
    rw [m,Option.getD_some] at e;rw [e]
  | none =>
    rw [m,Option.getD_none] at e
    unfold Copy.move at e
    dsimp only at e
    split at e
    · contradiction
    split at e
    · split at e <;> contradiction
    contradiction

theorem streamValid (v : Literal p m) (d : Seed s) (x i : ℤ) (n : ℕ) (c : Copy) :
    (Store.header s.next).optional.ok (stream v d x n c i) := by
  unfold stream
  split
  · exact valid _ _ _ _ _ _
  intro _ e;contradiction

theorem moveValid (v : Literal p m) (d : Seed s) (x i : ℤ) (n : ℕ)
    (w : Direct s.next.Q c) :
    let f := stream v d x n c
    (Store.header s.next).optional.ok ((decideMove c i f).replace (f i)) := by
  dsimp only
  cases e : decideMove c i (stream v d x n c) with
  | clear => intro _ g;contradiction
  | keep => exact streamValid _ _ _ _ _ _
  | move z j =>
    change (Store.header s.next).optional.ok (some z)
    rw [← fromBehind _ _ _ e]
    exact streamValid _ _ _ _ _ _
  | post z =>
    obtain ⟨k,b,rfl,_⟩ := comesFrom w _ _ e
    have c₁ := (sourceRange w b).2
    have c₂ := (targetRange w b).2
    have q : s.next.Q ≤ s.next.compute := Fabric.available _
    have a := stages s.next
    exact Store.valid_stamp _ _ (by omega) (by omega)
      (by change 0 < s.next.U;omega)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

