module

public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.List.Basic

/-! Several events of one date are carried out one after the other. The pieces for all dates are joined to one
sequence. Every date strictly inside a piece of the sequence is seen there with all its events. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion

variable {S E : Type} {R : S → E → S → Prop}

/-- A finite sequence of steps with the state before each step. -/
inductive Path (R : S → E → S → Prop) : List (S × E) → S → S → Prop
  | nil (a) : Path R [] a a
  | snoc {l a b c} (e : E) : Path R l a b → R b e c → Path R (l ++ [(b,e)]) a c

theorem Path.one {a b : S} (e : E) (h : R a e b) : Path R [(a,e)] a b := by
  simpa using Path.snoc e (.nil a) h

theorem Path.append {l m : List (S × E)} {a b c : S} (p : Path R l a b) (q : Path R m b c) : Path R (l ++ m) a c := by
  induction q with
  | nil => simpa using p
  | snoc e _ h ih => rw [← List.append_assoc]; exact .snoc e (ih p) h

theorem Path.states {l : List (S × E)} {a b : S} (p : Path R l a b) (e₀ : E) : ∃ (g : ℕ → S) (e : ℕ → E),
    g 0 = a ∧ g l.length = b ∧ (∀ w < l.length, R (g w) (e w) (g (w+1))) ∧
      (∀ x ∈ l, ∃ w < l.length, g w = x.1 ∧ e w = x.2) ∧ l.map Prod.snd = (List.range l.length).map e := by
  induction p with
  | nil a => exact ⟨fun _ => a,fun _ => e₀,rfl,rfl,by simp,by simp,by simp⟩
  | @snoc l a b c v p h ih =>
    obtain ⟨g,e,g0,g1,st,all,ls⟩ := ih
    refine ⟨fun w => if w ≤ l.length then g w else c,fun w => if w < l.length then e w else v,by simp [g0],by simp,
      fun w hw => ?_,fun x hx => ?_,?_⟩
    · simp only [List.length_append,List.length_singleton] at hw
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with q|q
      · simpa [q,q.le,Nat.succ_le_iff.mpr q] using st w q
      · subst q; simpa [g1] using h
    · rcases List.mem_append.mp hx with q|q
      · obtain ⟨w,hw,p1,p2⟩ := all x q
        exact ⟨w,by simp; omega,by simp [hw.le,p1],by simp [hw,p2]⟩
      · obtain rfl := List.mem_singleton.mp q
        exact ⟨l.length,by simp,by simp [g1],by simp⟩
    · rw [List.map_append,ls,List.length_append,List.length_singleton,List.range_succ,List.map_append]
      congr 1
      · exact List.map_congr_left fun w hw => by simp [List.mem_range.mp hw]
      · simp

/-- Start of block n, when block k has m k steps. -/
def start (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => start m n + m n

theorem start_mono (m : ℕ → ℕ) : Monotone (start m) := monotone_nat_of_le_succ fun n => by simp [start]

/-- The date of step w. -/
def dateOf (m : ℕ → ℕ) (N w : ℕ) : ℕ := Nat.findGreatest (fun n => start m n ≤ w) N

theorem date_low (m : ℕ → ℕ) (N w : ℕ) : start m (dateOf m N w) ≤ w :=
  Nat.findGreatest_spec (P := fun n => start m n ≤ w) (Nat.zero_le N) (by simp [start])

theorem date_ge {m : ℕ → ℕ} {N w n : ℕ} (h : n ≤ N) (k : start m n ≤ w) : n ≤ dateOf m N w :=
  Nat.le_findGreatest h k

theorem date_le (m : ℕ → ℕ) (N w : ℕ) : dateOf m N w ≤ N := Nat.findGreatest_le N

theorem date_eq {m : ℕ → ℕ} {N w n : ℕ} (h : n ≤ N) (k : start m n ≤ w) (u : w < start m (n+1)) : dateOf m N w = n := by
  refine le_antisymm ?_ (date_ge h k)
  by_contra! g
  have := start_mono m g
  have := date_low m N w
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem date_mono (m : ℕ → ℕ) (N : ℕ) : Monotone (dateOf m N) := fun _ _ h =>
  date_ge (date_le ..) ((date_low ..).trans h)

/-- Join the pieces for the dates 0,…,N-1. Block n of the sequence starts at `start m n`, in the state of date n. -/
theorem splice (F : ℕ → S) (l : ℕ → List (S × E)) (N : ℕ) (e₀ : E) (path : ∀ n < N, Path R (l n) (F n) (F (n+1)))
    (ne : ∀ n < N, l n ≠ []) :
    ∃ (f : ℕ → S) (e : ℕ → E) (m : ℕ → ℕ), (∀ n < N, 0 < m n) ∧ (∀ w < start m N, R (f w) (e w) (f (w+1))) ∧
      (∀ n ≤ N, f (start m n) = F n) ∧
      (∀ n < N, ∀ x ∈ l n, ∃ k, start m n ≤ k ∧ k < start m (n+1) ∧ f k = x.1 ∧ e k = x.2) ∧
      ∀ n < N, (l n).map Prod.snd = (List.range (m n)).map fun w => e (start m n+w) := by
  have ex (n : ℕ) : ∃ (g : ℕ → S) (e : ℕ → E), n < N → g 0 = F n ∧ g (l n).length = F (n+1) ∧
      (∀ w < (l n).length, R (g w) (e w) (g (w+1))) ∧ (∀ x ∈ l n, ∃ w < (l n).length, g w = x.1 ∧ e w = x.2) ∧
      (l n).map Prod.snd = (List.range (l n).length).map e := by
    by_cases h : n < N
    · obtain ⟨g,e,p⟩ := (path n h).states e₀
      exact ⟨g,e,fun _ => p⟩
    · exact ⟨fun _ => F n,fun _ => e₀,fun g => absurd g h⟩
  choose g e all using ex
  let m : ℕ → ℕ := fun n => (l n).length
  have pos (n) (h : n < N) : 0 < m n := List.length_pos_iff.mpr (ne n h)
  let f : ℕ → S := fun w => if dateOf m N w = N then F N else g (dateOf m N w) (w-start m (dateOf m N w))
  have at' (n) (h : n ≤ N) : f (start m n) = F n := by
    rcases h.lt_or_eq with q|rfl
    · have : dateOf m N (start m n) = n := date_eq h le_rfl (by simp only [start]; have := pos n q; omega)
      simp only [f,this,Nat.sub_self,ite_eq_right q.ne]
      exact (all n q).1
    · have : dateOf m n (start m n) = n := le_antisymm (date_le ..) (date_ge le_rfl le_rfl)
      simp only [f,this,ite_true]
  have inside (n w) (h : n < N) (a : start m n ≤ w) (b : w < start m (n+1)) : f w = g n (w-start m n) := by
    have : dateOf m N w = n := date_eq h.le a b
    simp only [f,this,ite_eq_right h.ne]
  refine ⟨f,fun w => e (dateOf m N w) (w-start m (dateOf m N w)),m,pos,fun w hw => ?_,at',fun n h x hx => ?_,fun n h => ?_⟩
  · have lt : dateOf m N w < N := by
      refine lt_of_le_of_ne (date_le ..) fun q => ?_
      have := date_low m N w
      rw [q] at this; omega
    obtain ⟨n,hn⟩ : ∃ n, dateOf m N w = n := ⟨_,rfl⟩
    rw [hn] at lt
    have a : start m n ≤ w := hn ▸ date_low m N w
    have b : w < start m (n+1) := by
      by_contra! q
      have := date_ge (N := N) (show n+1 ≤ N by omega) q
      omega
    simp only [hn]
    rw [inside n w lt a b]
    have step := (all n lt).2.2.1 (w-start m n) (by simp only [start,m] at a b ⊢; omega)
    by_cases c : w+1 < start m (n+1)
    · rw [inside n (w+1) lt (by omega) c,show w+1-start m n = w-start m n+1 by omega]
      exact step
    · have c : w+1 = start m (n+1) := by omega
      rw [c,at' (n+1) (by omega),← (all n lt).2.1]
      rwa [show w-start m n+1 = (l n).length by simp only [start,m] at a c ⊢; omega] at step
  · obtain ⟨w,hw,p,q⟩ := (all n h).2.2.2.1 x hx
    have b : start m n + w < start m (n+1) := by simp only [start,m]; omega
    have d : dateOf m N (start m n + w) = n := date_eq h.le (by omega) b
    refine ⟨start m n + w,by omega,b,?_,?_⟩
    · rw [inside n _ h (by omega) b]; simpa using p
    · simpa [d] using q
  · rw [(all n h).2.2.2.2]
    refine List.map_congr_left fun w hw => ?_
    have hw := List.mem_range.mp hw
    have d : dateOf m N (start m n + w) = n := date_eq h.le (by omega) (by simp only [start,m]; omega)
    simp [d]

/-- Flagged steps are counted block by block. -/
theorem count_blocks {e : ℕ → E} {m : ℕ → ℕ} {l : ℕ → List (S × E)} (q : E → Prop) [DecidablePred q] (N : ℕ)
    (h : ∀ n < N, (l n).map Prod.snd = (List.range (m n)).map fun w => e (start m n+w)) :
    ((List.range (start m N)).map e).countP (fun x => decide (q x)) =
      ((List.range N).map fun n => (l n).countP fun x => decide (q x.2)).sum := by
  induction N with
  | zero => simp [start]
  | succ N ih =>
    rw [start,List.range_add,List.map_append,List.countP_append,ih fun n a => h n (by omega),List.range_succ,
      List.map_append,List.sum_append,List.map_map]
    have := congrArg (List.countP fun x => decide (q x)) (h N (by omega))
    rw [List.countP_map] at this
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact congrArg _ this.symm

end Gacs.Paper.SteadyBirth.Erosion
