module

public import Cont.Walk

/-! **A row which obeys the local laws of the machine is complete or empty after a fixed time.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} (l : Life Q G L H M D N)

theorem sum_le {m : List ℕ} {f g : ℕ → ℕ} (h : ∀ k ∈ m, f k ≤ g k) : (m.map f).sum ≤ (m.map g).sum := by
  induction m with
  | nil => simp
  | cons x m ih =>
    have a := h x (List.mem_cons_self ..)
    have b := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons,List.sum_cons]; omega

/-- The odd events between two dates. -/
def oddsum (l : Life Q G L H M D N) (S K : ℕ) : ℕ := ((List.range K).map fun k => l.odds' (S+k+1)).sum

/-- What the date theorems ask of a stretch of torn rows. -/
structure Tape (l : Life Q G L H M D N) (S K : ℕ) (p : ℕ → List (Field × Label)) (BR HR BL HL : ℕ → ℤ → Prop) : Prop where
  path : ∀ n < K, Path (Good Q) (p n) (l.row (S+n)).field (l.row (S+(n+1))).field
  ne : ∀ n < K, p n ≠ []
  bendR : ∀ n < K, ∀ i, BR n i → ∃ x ∈ p n, Bend x.1 x.2.1 i
  hitR : ∀ n < K, ∀ i, HR n i → ∃ x ∈ p n, x.2.1 i
  bendL : ∀ n < K, ∀ i, BL n i → ∃ x ∈ p n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i
  hitL : ∀ n < K, ∀ i, HL n i → ∃ x ∈ p n, mirror Q x.2.2.1 i
  right : DateClocks Q (M+4*H) (D+4*H) (fun n => (l.row (S+n)).field) BR HR K
  left : DateClocks Q (M+4*H) (D+4*H) (fun n => ((l.row (S+n)).field).flip Q) BL HL K
  few : ((List.range K).map fun n => oddities (p n)).sum ≤ l.oddsum S K

theorem tape (q0 : 0 ≤ Q) {S K : ℕ} (s : 4*H ≤ S) (nN : S+K ≤ N) (tn : ∀ k < K, l.Torn (S+k)) :
    ∃ p BR HR BL HL, l.Tape S K p BR HR BL HL := by
  have ex (k : ℕ) : ∃ p : List (Field × Label), k < K → Path (Good Q) p (l.row (S+k)).field (l.row (S+(k+1))).field ∧
      p ≠ [] ∧ (∀ i, l.died (S+k+1) i → ((l.rowC (S+k) i).field,bell l (S+k) i) ∈ p) ∧ oddities p ≤ l.odds' (S+k+1) := by
    by_cases h : k < K
    swap
    · exact ⟨[],fun g => absurd g h⟩
    obtain ⟨p,a,b,o⟩ := walk (l := l) (n := S+k) q0 (by omega) (by omega) (tn k h)
    have f := row_fine (l := l) (n := S+k) (by omega)
    have one : Act Q (l.row (S+k)).field (l.row (S+k)).field still.1 still.2.1 :=
      act_idle (fun _ => ⟨.rfl,fun _ => ⟨rfl,.rfl,.rfl⟩⟩) ⟨rfl,rfl,rfl⟩
    refine ⟨((l.row (S+k)).field,still)::p,fun _ => ⟨?_,by simp,fun i d => List.mem_cons_of_mem _ (b _ ?_),?_⟩⟩
    · have one : Path (Good Q) [((l.row (S+k)).field,still)] (l.row (S+k)).field (l.row (S+k)).field :=
        .one still ⟨f.neat,f.neat,.inl ⟨fun q => q,one⟩⟩
      simpa [Nat.add_assoc] using one.append a
    · have := here_range (l := l) (.inl (died_on d))
      exact ⟨i,this.1,this.2,d,rfl⟩
    · unfold oddities at *
      rw [List.countP_cons]
      have : decide still.2.2 = false := decide_eq_false fun q => q
      simpa only [this,Bool.false_eq_true,ite_false,add_zero] using o
  choose p hp using ex
  have few : ((List.range K).map fun k => oddities (p k)).sum ≤ l.oddsum S K := by
    exact sum_le fun k hk => (hp k (List.mem_range.mp hk)).2.2.2
  have right := l.clocks (S := S) (K := K) (by omega) nN
  have left := l.flip.clocks (S := S) (K := K) (by omega) nN
  simp only [flip_row] at left
  have gone {k : ℕ} {i : ℤ} (h : l.hit (S+k+1) i) : l.died (S+k+1) (i+1) := ⟨_,h.2.choose_spec.1⟩
  have gone' {k : ℕ} {i : ℤ} (h : l.flip.hit (S+k+1) i) : l.died (S+k+1) (Q-2-i) := by
    have := h.2.choose_spec.1
    rw [flip_dies,show Q-1-(i+1) = Q-2-i by ring] at this
    exact ⟨_,this⟩
  have back2 (i : ℤ) : Q-1-(Q-1-i) = i := by ring
  have bendR (k) (h : k < K) (i) (b : l.hit (S+k+1) i ∧ l.load (S+k) (i+1) ≤ l.load (S+k) i) :
      ∃ x ∈ p k, Bend x.1 x.2.1 i := by
    obtain ⟨b,ld⟩ := b
    refine ⟨_,(hp k h).2.2.1 _ (gone b),⟨by ring,b⟩,_,_,Shape.cell_on ⟨(hit_open b).1,fun q => died_off q.1 b.1⟩,
      Shape.cell_on ⟨(hit_open b).2.1,by simp⟩,ld⟩
  have hitR (k) (h : k < K) (i) (b : l.hit (S+k+1) i) : ∃ x ∈ p k, x.2.1 i := ⟨_,(hp k h).2.2.1 _ (gone b),⟨by ring,b⟩⟩
  have hitL (k) (h : k < K) (i) (b : l.flip.hit (S+k+1) i) : ∃ x ∈ p k, mirror Q x.2.2.1 i :=
    ⟨_,(hp k h).2.2.1 _ (gone' b),⟨by ring,by rwa [back2]⟩⟩
  have bendL (k) (h : k < K) (i) (b : l.flip.hit (S+k+1) i ∧ l.flip.load (S+k) (i+1) ≤ l.flip.load (S+k) i) :
      ∃ x ∈ p k, Bend (x.1.flip Q) (mirror Q x.2.2.1) i := by
    obtain ⟨b,ld⟩ := b
    have b' : l.flip.hit (S+k+1) (Q-1-(Q-1-i)) := by rwa [back2]
    obtain ⟨x,y,_,z⟩ := hit_left b'
    refine ⟨_,(hp k h).2.2.1 _ (gone' b),⟨by ring,b'⟩,_,_,
      congrArg (Option.map _) (Shape.cell_on (a := l.rowC (S+k) (Q-2-i)) (i := Q-1-i) ⟨x,fun q => died_off q.1 z⟩),
      congrArg (Option.map _) (Shape.cell_on (a := l.rowC (S+k) (Q-2-i)) (i := Q-1-(i+1)) ⟨?_,?_⟩),ld⟩
    · rwa [show Q-1-(i+1) = Q-1-i-1 by ring]
    · rintro ⟨_,q⟩; omega
  exact ⟨p,_,_,_,_,fun k h => (hp k h).1,fun k h => (hp k h).2.1,bendR,hitR,bendL,hitL,right,left,few⟩

/-- A row which is broken over a long time is complete or empty at the end. The time is longer when there are odd events. -/
theorem broken (q0 : 0 ≤ Q) {S K : ℕ} (s : 4*H ≤ S) (nN : S+K ≤ N) (tn : ∀ k < K, l.Torn (S+k))
    (late : (135*Q.toNat+181+360*l.oddsum S K)*(221*(M+4*H+2+(D+4*H+2))) < K ∨
      (l.oddsum S K = 0 ∧ wearTime Q (M+4*H+2) (D+4*H+2) < K)) :
    (∀ j, 0 ≤ j → j < Q-1 → l.link (S+K) j) ∨ ∀ i, ¬l.here (S+K) i := by
  obtain ⟨p,_,_,_,_,t⟩ := l.tape q0 s nN tn
  have main : Full Q (l.row (S+K)).field ∨ Bare (l.row (S+K)).field := by
    rcases late with late|⟨z,late⟩
    · exact dates_decided (F := fun k => (l.row (S+k)).field) p t.path t.ne t.bendR t.hitR t.bendL t.hitL t.right t.left t.few late
    · exact dates_complete_or_empty (F := fun k => (l.row (S+k)).field) p t.path t.ne t.bendR t.hitR t.bendL t.hitL t.right t.left
        (by have := t.few; omega) (by omega)
  exact main.imp id fun h i o => Shape.cell_none.mp (h i) o

end
end Gacs.Paper.SteadyBirth.Erosion.Life
