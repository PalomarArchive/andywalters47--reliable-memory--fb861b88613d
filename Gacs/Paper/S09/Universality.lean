module

public import Gacs.Paper.S09.Computation

/-! Definition 9.2 read literally for scalar tracks, pp. 79–81.
The obstruction in #4026 already applies at t = 1 and to an
output well inside both intervals. No length comparison is needed. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

def efficient (V : Computer) :=
  ∀ M : Computer, ∃ (p : Text) (c d : ℕ), 0 < c ∧ 0 < d ∧
    ∀ X Y s t, 0 < s → 0 < t → result M X s t Y →
      result V (p ++ X) (c*s) (d*t) Y

def paintOne (b : Letter) : Transition (Tape 0) :=
  fun (_,s,_) => if s 0 = .zero ∧ s 1 = .star then ![.zero,b] else s

/-- Writing b on a zero input once, leaving every other
cell untouched, is a standard computing rule under 3.5. -/
theorem paint_standard (b : Letter) : Standard (paintOne b) Input Output := by
  constructor
  · intro l c r
    funext j
    simp only [paintOne,Input]
    split
    · rename_i h
      exact h.1.symm
    · rfl
  · apply (monotone_iff _ _).mpr
    intro l c r j e
    change c 1 ≠ .star at e
    simp [Output,paintOne,e]
  · intro l c r h
    have a : c 0 = .delimiter := h 0
    simp [paintOne,a]
  · simp [paintOne]

def writer (b : Letter) : Computer := ⟨0,paintOne b,paint_standard b⟩
def zeros (s : ℕ) : Text := List.replicate s .zero

/-- For every positive output length the two constant answers
are both available in one step on the same all-zero input. -/
theorem write_once (b : Letter) (ne : b ≠ .star) (s : ℕ) :
    result (writer b) (zeros s) (s+1) 1 (List.replicate s b) := by
  refine ⟨by simp [zeros],by simp,?_⟩
  intro n hn
  have inside : 0 < (n : ℤ)+1 ∧ (n : ℤ)+1 < ↑(s+1:ℕ) := by omega
  have e : output (writer b) (zeros s) (s+1) 1 (n+1) = b := by
    simp [output,evolve,nextRow,triple,writer,paintOne,setup,inside,initialized,zeros,
      List.getElem?_replicate,show n < s by omega]
  rw [e,List.getElem?_replicate,ite_eq_left (by omega : n < s)]
  exact ⟨ne,rfl⟩

/-- Away from the finite prefix and the walls the universal
initial state is independent of the program and space factor. -/
theorem after_program (k : ℕ) (p : Text) (s c : ℕ) (hc : 0 < c)
    (x : ℤ) (l : p.length < x) (r : x ≤ s) :
    setup k (p ++ zeros s) (c*(s+1)) x = initialized k .zero := by
  have large := Nat.le_mul_of_pos_left (s+1) hc
  have e : 0 < x ∧ x < ↑(c*(s+1):ℕ) := by omega
  have lo : p.length ≤ (x-1).toNat := by omega
  have hi : (x-1).toNat - p.length < s := by omega
  rw [setup,ite_eq_left e,List.getElem?_append_right lo,zeros,
    List.getElem?_replicate,ite_eq_left hi]
  rfl

/-- Applying Definition 9.2 to a writer forces the prescribed
letter throughout the old interior at every later date. -/
theorem letter_after (M : Computer) (p : Text) (c d s t n : ℕ) (b : Letter)
    (h : result M (p ++ zeros s) (c*(s+1)) (d*1) (List.replicate s b))
    (hc : 0 < c) (time : d ≤ t) (place : n < s) :
    output M (p ++ zeros s) (c*(s+1)) t (n+1) = b := by
  have a := stable M _ _ h (u := t) (by omega)
  have l := (a.2.2 n (lt_of_lt_of_le (by omega : n+1 < s+1)
    (Nat.le_mul_of_pos_left _ hc))).2
  rw [List.getElem?_replicate,ite_eq_left place] at l
  exact (Option.some.inj l).symm

/-- No standard nearest-neighbor computer with the stated
scalar tracks can obey the exact constant-time-factor equation
of 9.2 for all s,t. This leaves room for the charged input
distribution and output collection required by the application. -/
theorem no_literal91 (M : Computer) : ¬efficient M := by
  intro universal
  obtain ⟨p,c,d,hc,_,p₀⟩ := universal (writer .zero)
  obtain ⟨r,e,f,he,_,p₁⟩ := universal (writer .one)
  let t := d + f
  let n := p.length + r.length + t
  let s := n+t+1
  have lt : n < s := by unfold s; omega
  have l := letter_after M p c d s t n .zero
    (p₀ _ _ _ _ (Nat.succ_pos _) (by decide) (write_once _ (by decide) s))
    hc (by unfold t; omega) lt
  have a := letter_after M r e f s t n .one
    (p₁ _ _ _ _ (Nat.succ_pos _) (by decide) (write_once _ (by decide) s))
    he (by unfold t; omega) lt
  have eq : output M (p ++ zeros s) (c*(s+1)) t (n+1) =
      output M (r ++ zeros s) (e*(s+1)) t (n+1) := by
    unfold output
    apply congrFun
    apply cone
    intro y low high
    exact (after_program _ p s c hc y (by unfold n at low; omega) (by unfold s; omega)).trans
      (after_program _ r s e he y (by unfold n at low; omega) (by unfold s; omega)).symm
  rw [l,a] at eq
  contradiction

end
end Gacs.Paper.Nine
