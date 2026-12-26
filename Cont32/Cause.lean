module

public import Cont32.Machine

/-! Why a cell is flagged. If the shown letters break the timing or the rule, then within
about a period either a move was made which the automaton does not have, or the hand made
too few moves in a full period, or a whole turn in too short a time, or none at all for a
while after a wrap. The clock lemma prices the last three. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple line localRow)
open Seven (Paths MarkedRule timeMark Det Rand attach tick ticks)
open scoped Classical
noncomputable section
namespace Machine
variable {m : ℕ} {q : ℕ} {Tr : MarkedRule q} {w : Paths (bits m q)} {x : ℤ}

theorem wraps {n : ℕ} (ok : legal m Tr w x n) (ne : out m (w (n+1) x) ≠ out m (w n x)) :
    hand m (w n x) + 1 = 2^m ∧ ∃ j, out m (w (n+1) x) =
      attach (Tr ((code m (w n x)).2.2.1,out m (w n x),(code m (w n x)).2.2.2)) j ∧ w (n+1) x = move m Tr (localRow line w n x) j := by
  rcases ok with e | ⟨j,e⟩
  · exact absurd (congrArg _ e) ne
  · have o := out_move (Tr := Tr) (localRow line w n x) j
    rw [← e,center] at o
    by_cases h : hand m (w n x) + 1 = 2^m
    · rw [ite_eq_left h] at o; exact ⟨h,j,o,e⟩
    · rw [ite_eq_right h] at o; exact absurd o ne

variable (M g m) in
/-- The clock cell with 2^m positions. A period is about M·g rows. -/
def clock (hM : 16000004 ≤ M) (hg : 0 < g) : Cell where
  lo := (M-4)*g
  up := (M+4)*g
  pos := by nlinarith [Nat.mul_le_mul (show 17 ≤ M-4 by omega) hg]
  ordered := Nat.mul_le_mul_right _ (by omega)
  close := by
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  raw q := bits m q
  init := init m
  out := out m
  back := out_init m

variable {M g : ℕ} {hM : 16000004 ≤ M} {hg : 0 < g}

theorem cause (big : 1 ≤ m) (mark : timeMark Tr) {k : ℕ} (st : ∃ a, w 0 x = init m a)
    (bad : (clock m M g hM hg).wrong Tr w k x) :
    (∃ j < k, k ≤ j+(M+4)*g+2 ∧ ¬legal m Tr w x j) ∨
    (∃ v, v+(M+4)*g ≤ k ∧ k ≤ v+(M+4)*g+1 ∧ count m Tr w x v (v+(M+4)*g) < 2^m) ∨
    (∃ u < k, k ≤ u+(M+4)*g+1 ∧ 2^m ≤ count m Tr w x u (u+(M-4)*g)) ∨
    ∃ u < k, k ≤ u+(M+4)*g+1 ∧ count m Tr w x u (u+2*g) = 0 := by
  have two : 2 ≤ 2^m := by calc 2 = 2^1 := rfl
                         _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) big
  by_contra no
  push Not at no
  obtain ⟨n1,n2,n3,n4⟩ := no
  have quiet {v n : ℕ} (l : v ≤ n) (nk : n ≤ k) (f : k ≤ v+(M+4)*g+2)
      (same : ∀ j, v ≤ j → j ≤ n → out m (w j x) = out m (w n x)) :
      hand m (w n x) = hand m (w v x) + count m Tr w x v n :=
    hand_count mark l (fun j a b => n1 j (by omega) (by omega)) same
  rcases bad with ⟨⟨pos,ne⟩,nf⟩ | ⟨le,same⟩
  swap
  · have le : (M+4)*g ≤ k := le
    have h := quiet (v := k-(M+4)*g) (by omega) le_rfl (by omega) same
    have := n2 (k-(M+4)*g) (by omega) (by omega)
    rw [show k-(M+4)*g+(M+4)*g = k by omega] at this
    have := hand_lt m (w k x)
    omega
  obtain ⟨p,rfl⟩ : ∃ p, k = p+1 := ⟨k-1,by omega⟩
  have ne : out m (w (p+1) x) ≠ out m (w p x) := ne
  obtain ⟨last,c,oc,_⟩ := wraps (n1 p (by omega) (by omega)) ne
  have ex : ∃ u, ∀ j, u ≤ j → j ≤ p → out m (w j x) = out m (w p x) :=
    ⟨p,fun j a b => by rw [show j = p by omega]⟩
  obtain ⟨u,hu,low⟩ : ∃ u, (∀ j, u ≤ j → j ≤ p → out m (w j x) = out m (w p x)) ∧
      ∀ v < u, ¬∀ j, v ≤ j → j ≤ p → out m (w j x) = out m (w p x) :=
    ⟨Nat.find ex,Nat.find_spec ex,fun v => Nat.find_min ex⟩
  have up : u ≤ p := by
    by_contra h
    exact low p (by omega) fun j a b => by rw [show j = p by omega]
  have edge : u = 0 ∨ out m (w (u-1) x) ≠ out m (w u x) := by
    by_contra h
    push Not at h
    refine low (u-1) (by omega) fun j a b => ?_
    rcases (show j = u-1 ∨ u ≤ j by omega) with rfl | c
    · rw [h.2,hu u le_rfl up]
    · exact hu j c b
  by_cases far : u+(M+4)*g ≤ p
  · have h := quiet (v := p-(M+4)*g) (n := p) (by omega) (by omega) (by omega) fun j a b => hu j (by omega) b
    have := n2 (p-(M+4)*g) (by omega) (by omega)
    rw [show p-(M+4)*g+(M+4)*g = p by omega] at this
    omega
  have zero : hand m (w u x) = 0 := by
    rcases edge with rfl | e
    · obtain ⟨a,e⟩ := st
      rw [e,hand_init]
    · obtain ⟨v,rfl⟩ : ∃ v, u = v+1 := by
        rcases u with _ | v
        · exact absurd rfl e
        · exact ⟨v,rfl⟩
      obtain ⟨l,c,_,h⟩ := wraps (n1 v (by omega) (by omega)) e.symm
      rw [h,hand_move,center,ite_eq_left l]
  have cnt := quiet (v := u) (n := p) up (by omega) (by omega) hu
  rw [zero,zero_add] at cnt
  have sin : (clock m M g hM hg).since w u (p+1) x := ⟨by omega,fun j a b => hu j a (by omega),edge⟩
  by_cases early : u+(M-4)*g ≤ p+1
  swap
  · have := n3 u (by omega) (by omega)
    have mono : count m Tr w x u (p+1) ≤ count m Tr w x u (u+(M-4)*g) := count_mono le_rfl (by omega)
    have t : tick (moves m Tr) x p w := by
      rcases n1 p (by omega) (by omega) with e | e
      · exact absurd (congrArg _ e) ne
      · exact e
    rw [count_succ up,ite_eq_left t] at mono
    omega
  have some : ∃ j, u ≤ j ∧ j < p ∧ tick (moves m Tr) x j w := by
    by_contra none
    push Not at none
    have : count m Tr w x u p = 0 := Finset.sum_eq_zero fun j hj => by
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hj
      exact ite_eq_right (none j a b)
    omega
  obtain ⟨κ,⟨uκ,κp,tκ⟩,first⟩ : ∃ κ, (u ≤ κ ∧ κ < p ∧ tick (moves m Tr) x κ w) ∧
      ∀ j < κ, ¬(u ≤ j ∧ j < p ∧ tick (moves m Tr) x j w) :=
    ⟨Nat.find some,Nat.find_spec some,fun v => Nat.find_min some⟩
  have calm : w κ x = w u x := still uκ (fun j a b => n1 j (by omega) (by omega))
    fun j a b t => first j b ⟨a,by omega,t⟩
  have st := stored κp (fun j a b => n1 j (by omega) (by omega)) tκ (by rw [calm,zero]) fun j a b => by
    have h := quiet (v := u) (n := j) (by omega) (by omega) (by omega) fun i c d =>
      (hu i c (by omega)).trans (hu j (by omega) b.le).symm
    have : 1 ≤ count m Tr w x u j := by
      refine le_trans ?_ (count_mono (a := u) (b := κ) (c := κ+1) uκ a)
      rw [count_succ le_rfl,ite_eq_left tκ]; omega
    omega
  have slow : ¬16*(κ+1) ≤ 16*u+(M-4)*g := fun h => nf ⟨u,sin,early,κ,uκ,h,by
    change Det (out m (w (p+1) x)) = Tr (out m (w κ (x-1)),out m (w κ x),out m (w κ (x+1)))
    rw [oc,Seven.det_attach,st,hu κ uκ κp.le]⟩
  refine n4 u (by omega) (by omega) (Finset.sum_eq_zero fun j hj => ?_)
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hj
  have wide : 48*g ≤ (M-4)*g := Nat.mul_le_mul_right _ (by omega)
  exact ite_eq_right fun t => first j (by omega) ⟨a,by omega,t⟩

end Machine
end
end Cont32
