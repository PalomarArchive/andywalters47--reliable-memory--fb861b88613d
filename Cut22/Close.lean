module

public import Cut22.Walk

/-! A permanently blank end yields a fixed one-sided deadline. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} (l : Life Q G L H M D N)

theorem pinned (width : Q = 109) (blank : ∀ t ≤ N, ¬l.on t (Q-1))
    (small : M ≤ 3200007*H) (die : D ≤ 6000*H)
    {n : ℕ} (late : 370000000004*H ≤ n) (nN : n ≤ N) : ∀ i, ¬l.on n i := by
  have q0 : 0 ≤ Q := by omega
  have pos : 0 < H := l.pos.trans_le l.wide
  obtain ⟨K,rfl⟩ : ∃ K, n = 4*H+K := ⟨n-4*H,by omega⟩
  have ex (k : ℕ) : ∃ p : List (Field × Label), k < K → Path (Good Q) p (l.row (4*H+k)).field (l.row (4*H+(k+1))).field ∧
      p ≠ [] ∧ ∀ i, l.died (4*H+k+1) i → ((l.rowC (4*H+k) i).field,bell l (4*H+k) i) ∈ p := by
    by_cases h : k < K
    swap
    · exact ⟨[],fun g => absurd g h⟩
    obtain ⟨p,a,b⟩ := walk blank (l := l) (n := 4*H+k) q0 (by omega) (by omega)
    have f := row_fine blank (l := l) (n := 4*H+k) (by omega)
    obtain ⟨e,c,_⟩ := Via.act f f (act_idle (fun _ => ⟨.rfl,fun _ => ⟨rfl,.rfl,.rfl⟩⟩) ⟨rfl,rfl,rfl⟩)
    refine ⟨((l.row (4*H+k)).field,still)::p,fun _ => ⟨?_,by simp,fun i d => List.mem_cons_of_mem _ (b _ ?_)⟩⟩
    · have one : Path (Good Q) [((l.row (4*H+k)).field,still)] (l.row (4*H+k)).field (l.row (4*H+k)).field :=
        .one still ⟨f.sound,f.sound,act_idle (fun _ => ⟨.rfl,fun _ => ⟨rfl,.rfl,.rfl⟩⟩) ⟨rfl,rfl,rfl⟩,f.empty,f.empty⟩
      simpa [Nat.add_assoc] using one.append a
    · have := here_range (l := l) (.inl (died_on d))
      exact ⟨i,this.1,this.2,d,rfl⟩
  choose p hp using ex
  have right := l.clocks (S := 4*H) (K := K) (by omega) nN
  have left := l.flip.clocks (S := 4*H) (K := K) (by omega) nN
  simp only [flip_row] at left
  have gone {k : ℕ} {i : ℤ} (h : l.hit (4*H+k+1) i) : l.died (4*H+k+1) (i+1) := ⟨_,h.2.choose_spec.1⟩
  have gone' {k : ℕ} {i : ℤ} (h : l.flip.hit (4*H+k+1) i) : l.died (4*H+k+1) (Q-2-i) := by
    have := h.2.choose_spec.1
    rw [flip_dies,show Q-1-(i+1) = Q-2-i by ring] at this
    exact ⟨_,this⟩
  have back2 (i : ℤ) : Q-1-(Q-1-i) = i := by ring
  have main := dates_pinned (Q := Q) (F := fun k => (l.row (4*H+k)).field) p
    (fun k h => (hp k h).1) (fun k h => (hp k h).2.1)
    (fun k h i b => ?_) (fun k h i b => ⟨_,(hp k h).2.2 _ (gone b),⟨by ring,b⟩⟩)
    (fun k h i b => ?_) (fun k h i b => ⟨_,(hp k h).2.2 _ (gone' b),?_⟩) right left width (by omega) (by omega) pos (by omega)
  · exact fun i o => Shape.cell_none.mp (main i) (.inl o)
  · obtain ⟨b,ld⟩ := b
    refine ⟨_,(hp k h).2.2 _ (gone b),⟨by ring,b⟩,_,_,Shape.cell_on ⟨(hit_open b).1,fun q => died_off q.1 b.1⟩,
      Shape.cell_on ⟨(hit_open b).2.1,by simp⟩,ld⟩
  · obtain ⟨b,ld⟩ := b
    have b' : l.flip.hit (4*H+k+1) (Q-1-(Q-1-i)) := by rwa [back2]
    obtain ⟨x,y,_,z⟩ := hit_left b'
    refine ⟨_,(hp k h).2.2 _ (gone' b),⟨by ring,b'⟩,_,_,
      congrArg (Option.map _) (Shape.cell_on (a := l.rowC (4*H+k) (Q-2-i)) (i := Q-1-i) ⟨x,fun q => died_off q.1 z⟩),
      congrArg (Option.map _) (Shape.cell_on (a := l.rowC (4*H+k) (Q-2-i)) (i := Q-1-(i+1)) ⟨?_,?_⟩),ld⟩
    · rwa [show Q-1-(i+1) = Q-1-i-1 by ring]
    · rintro ⟨_,q⟩; omega
  · exact ⟨by ring,by rwa [back2]⟩

end
end Gacs.Paper.Contested.Erosion.Life
