module

public import Gacs.Paper.Uniform.LiveProcSchedule

/-! §19.11. An invariant on real Process observations.
A repeat at an unchanged age or a single age advance both
preserve it. A vote made from three prior passes persists
even if unrelated data or commands change. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


structure Tracks (v : Visit) (u : ℕ) (b : Bool) (x : Thread) : Prop where
  old : u < cut v → (x 8 ^^ x 110) = b
  prepared : markedAt v < u → x 108 = b
  computed : loadedAt v < u → x 50 = b
  stored : ∀ r : Fin 3, storedAt v r < u → x (10+2*r.val) = b
  committed : cut v < u → x 8 = b

variable {v : Visit} {u u' : ℕ} {b : Bool} {x y : Thread}

theorem Tracks.start (h : (x 8 ^^ x 110) = b) : Tracks v 0 b x :=
  ⟨fun _ => h,fun a => False.elim (by omega),fun a => False.elim (by omega),
    fun _ a => False.elim (by omega),fun a => False.elim (by omega)⟩

theorem Tracks.majority (st : Tracks v u b x) (k : cut v ≤ u) : tallyVote x = b := by
  have h (r : Fin 3) := st.stored r ((fits v r).trans_le k)
  have a : x 10 = b := h 0
  have c : x 12 = b := h 1
  have d : x 14 = b := h 2
  rw [tallyVote,a,c,d]; cases b <;> rfl

def applied (v : Visit) (u : ℕ) (x y : Thread) :=
  ∀ k, test k → y k = effect (event v u) x k

variable (st : Tracks v u b x) (f : applied v u x y) (l : u ≤ u') (r : u' ≤ u+1)

private theorem unchanged8 (n : event v u ≠ .commit) (d : applied v u x y) : y 8 = x 8 := by
  rw [d 8 (.inl (.inl rfl))]
  cases h : event v u with
  | commit => exact (n h).elim
  | store a => simp only [effect,Systematic.transfer,ite_eq_right (show 8 ≠ 10+2*a by omega)]
  | _ => rfl

private theorem smallRound {j : ℕ} (e : event v u = .store j) : j < 3 := by
  unfold event roundAt phase at e
  split_ifs at e
  have w := times v
  obtain rfl := Event.store.inj e
  apply (Nat.div_lt_iff_lt_mul (by omega)).2;omega

private theorem unchanged110 (d : applied v u x y) : y 110 = x 110 := by
  rw [d 110 (.inr (.inl rfl))]
  cases h : event v u with
  | store a =>
    have := smallRound h
    simp only [effect,Systematic.transfer,ite_eq_right (show 110 ≠ 10+2*a by omega)]
  | _ => rfl

include st f r
private theorem preparedNext (g : markedAt v < u') : y 108 = b := by
  rw [f 108 (.inl (.inr rfl))]
  have a := onTime v u
  cases e : event v u with
  | mark =>
    rw [e] at a
    exact st.old a
  | store n =>
    have d : markedAt v ≠ u := by rintro rfl;rw [firstMark] at e;contradiction
    have p := smallRound e
    simp only [effect,Systematic.transfer,ite_eq_right (show 108 ≠ 10+2*n by omega)]
    exact st.prepared (by omega)
  | _ =>
    have d : markedAt v ≠ u := by intro k;rw [← k,firstMark] at e;contradiction
    exact st.prepared (by omega)


private theorem computedNext (g : loadedAt v < u') : y 50 = b := by
  rw [f 50 (.inr (.inr (.inl rfl)))]
  have a := onTime v u
  cases e : event v u with
  | load =>
    rw [e] at a
    exact st.prepared a
  | store n =>
    have p := smallRound e
    have d : loadedAt v ≠ u := by intro k;rw [← k,firstLoad] at e;contradiction
    simp only [effect,Systematic.transfer,ite_eq_right (show 50 ≠ 10+2*n by omega)]
    exact st.computed (by omega)
  | _ =>
    have d : loadedAt v ≠ u := by intro k;rw [← k,firstLoad] at e;contradiction
    exact st.computed (by omega)

private theorem written (j : Fin 3) (g : storedAt v j < u') : y (10+2*j.val) = b := by
  have test₀ : test (10+2*j.val) := .inr (.inr (.inr ⟨j,by
    unfold low Slot.box Slot.vote;simp only [Bool.toNat_false];omega⟩))
  rw [f _ test₀]
  by_cases e : event v u = .store j.val
  · rw [e,effect,Systematic.transfer,ite_eq_left rfl]
    have o := onTime v u
    rw [e] at o
    exact st.computed o
  have d : storedAt v j ≠ u := by intro k;exact e (k ▸ firstStore v j)
  have good := st.stored j (by omega)
  cases z : event v u with
  | store n =>
    have h : n ≠ j.val := by rintro rfl;exact e z
    rw [effect,Systematic.transfer,ite_eq_right (by omega)];exact good
  | idle => exact good
  | commit => rw [effect,voted,ite_eq_right (by omega)];exact good
  | mark => rw [effect,mark,ite_eq_right (by omega)];exact good
  | load => rw [effect,Systematic.transfer,ite_eq_right (by omega)];exact good

theorem Tracks.advance (left : u ≤ u') : Tracks v u' b y := by
  refine ⟨?_,preparedNext st f r,computedNext st f r,written st f r,?_⟩
  · intro t
    have d : event v u ≠ .commit := by
      intro e
      have o := onTime v u
      rw [e,ordered] at o
      omega
    rw [unchanged8 d f,unchanged110 f];exact st.old (by omega)
  intro k
  by_cases q : event v u = .commit
  · have o := onTime v u
    rw [q,ordered] at o
    rw [f _ (.inl (.inl rfl)),q,effect,voted,ite_eq_left rfl]
    exact st.majority o
  have d : cut v ≠ u := by intro eq;exact q (eq ▸ firstCommit v)
  rw [unchanged8 q f];exact st.committed (by omega)

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
