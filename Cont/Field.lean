module

public import Cont.Gone

/-! Whole rows with protected true ends and last moment contacts. A cell has one mark for each side. The mark for a side
is lost at a call which sees a lasting partner there, or when a partner in a last moment contact dies. In the machine
there is one mark. The two dates differ only while such a partner is still there. A row which looks to the right uses
the right marks only, so a double contact needs no special case. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

structure Site where
  lev : ℕ
  right : Bool
  left : Bool

structure Field where
  cell : ℤ → Option Site
  link : ℤ → Prop
  gave : ℤ → Prop
  took : ℤ → Prop

/-- The row as seen from an open side on the right. -/
def Field.view (a : Field) : Row := ⟨fun i => (a.cell i).map fun z => ⟨z.lev,z.right⟩,a.link,a.gave,a.took⟩

def Field.flip (Q : ℤ) (a : Field) : Field :=
  ⟨fun i => (a.cell (Q-1-i)).map fun z => ⟨z.lev,z.left,z.right⟩,fun i => a.link (Q-2-i),fun i => a.took (Q-2-i),
    fun i => a.gave (Q-2-i)⟩

/-- `hr i`: this event kills the partner i+1 of i after a last moment contact. `hl i`: the same for i-1. -/
inductive Act (Q : ℤ) (a b : Field) (hr hl : ℤ → Prop) : Prop
  | idle : (∀ i, ¬hr i) → (∀ i, ¬hl i) → b.cell = a.cell → b.link = a.link → b.gave = a.gave → b.took = a.took →
      Act Q a b hr hl
  | markRight (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z →
      b.cell = Function.update a.cell i (some ⟨z.lev,true,z.left⟩) → b.link = a.link → b.gave = a.gave →
      b.took = a.took → Act Q a b hr hl
  | markLeft (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z →
      b.cell = Function.update a.cell i (some ⟨z.lev,z.right,true⟩) → b.link = a.link → b.gave = a.gave →
      b.took = a.took → Act Q a b hr hl
  | clearRight (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z → (i < Q-1 → a.link i) →
      (∀ w, a.cell (i+1) = some w → w.lev ≤ z.lev) → b.cell = Function.update a.cell i (some ⟨z.lev,false,z.left⟩) →
      b.link = a.link → b.gave = a.gave → b.took = a.took → Act Q a b hr hl
  | clearLeft (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z → (0 < i → a.link (i-1)) →
      (∀ w, a.cell (i-1) = some w → w.lev ≤ z.lev) → b.cell = Function.update a.cell i (some ⟨z.lev,z.right,false⟩) →
      b.link = a.link → b.gave = a.gave → b.took = a.took → Act Q a b hr hl
  | release (i z l) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z → (i < Q-1 → a.link i) →
      (0 < i → a.link (i-1)) → (∀ w, a.cell (i+1) = some w → w.lev ≤ z.lev) →
      (∀ w, a.cell (i-1) = some w → w.lev ≤ z.lev) → b.cell = Function.update a.cell i (some ⟨l,false,false⟩) →
      b.link = a.link → b.gave = a.gave → b.took = a.took → Act Q a b hr hl
  /-- A cell with an open side dies. On an open side the neighbour can lose its mark for this side. -/
  | die (i z) : (∀ j, hr j → j = i-1 ∧ a.cell j ≠ none ∧ ¬a.link j) →
      (∀ j, hl j → j = i+1 ∧ a.cell j ≠ none ∧ ¬a.link i) → a.cell i = some z →
      ((i < Q-1 ∧ ¬a.link i) ∨ (0 < i ∧ ¬a.link (i-1))) →
      (a.link i → a.link (i+1) → a.gave (i+1) → ∀ z w, a.cell (i+1) = some z → a.cell (i+2) = some w →
        0 < z.lev → z.lev < w.lev → z.right = true) →
      (a.link (i-1) → a.link (i-2) → a.took (i-2) → ∀ z w, a.cell (i-1) = some z → a.cell (i-2) = some w →
        0 < z.lev → z.lev < w.lev → z.left = true) →
      b.cell i = none → (∀ j, j ≠ i → j ≠ i-1 → j ≠ i+1 → b.cell j = a.cell j) →
      (b.cell (i-1) = a.cell (i-1) ∨ (hr (i-1) ∧ ∃ w, a.cell (i-1) = some w ∧ z.lev ≤ w.lev ∧
        b.cell (i-1) = some ⟨w.lev,false,w.left⟩)) →
      (b.cell (i+1) = a.cell (i+1) ∨ (hl (i+1) ∧ ∃ w, a.cell (i+1) = some w ∧ z.lev ≤ w.lev ∧
        b.cell (i+1) = some ⟨w.lev,w.right,false⟩)) →
      (∀ j, b.link j ↔ a.link j ∧ j ≠ i ∧ j ≠ i-1) →
      (∀ j, b.gave j ↔ a.gave j ∧ j ≠ i ∧ j ≠ i-1) → (∀ j, b.took j ↔ a.took j ∧ j ≠ i ∧ j ≠ i-1) → Act Q a b hr hl
  | give (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z → z.right = false → z.left = false → z.lev < top →
      a.link (i-1) → a.cell (i+1) = none →
      b.cell = Function.update a.cell (i+1) (some ⟨z.lev+1,false,false⟩) → b.link i →
      (∀ j, j ≠ i → j ≠ i+1 → (b.link j ↔ a.link j)) → b.gave i → (∀ j, j ≠ i → (b.gave j ↔ a.gave j)) →
      b.took = a.took → Act Q a b hr hl
  | back (i z) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i = some z → z.right = false → z.left = false → z.lev < top →
      a.link i → a.cell (i-1) = none →
      b.cell = Function.update a.cell (i-1) (some ⟨z.lev+1,false,false⟩) → b.link (i-1) →
      (∀ j, j ≠ i-1 → j ≠ i-2 → (b.link j ↔ a.link j)) → b.took (i-1) → (∀ j, j ≠ i-1 → (b.took j ↔ a.took j)) →
      b.gave = a.gave → Act Q a b hr hl
  | join (i) : (∀ i, ¬hr i) → (∀ i, ¬hl i) → a.cell i ≠ none → a.cell (i+1) ≠ none → b.cell = a.cell →
      (∀ j, b.link j ↔ a.link j ∨ j = i) → b.gave = a.gave → b.took = a.took → Act Q a b hr hl

theorem flip_field_update {Q : ℤ} {a b : Field} {i : ℤ} {v : Site} (e : b.cell = Function.update a.cell i (some v)) :
    (b.flip Q).cell = Function.update (a.flip Q).cell (Q-1-i) (some ⟨v.lev,v.left,v.right⟩) := by
  funext j
  by_cases h : j = Q-1-i
  · subst h; simp [Field.flip,e]
  · rw [Function.update_of_ne h]
    simp only [Field.flip,e]
    rw [Function.update_of_ne (by omega)]

theorem flip_flip (Q : ℤ) (a : Field) : (a.flip Q).flip Q = a := by
  obtain ⟨c,l,g,t⟩ := a
  simp only [Field.flip,Field.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i
  · rw [show Q-1-(Q-1-i) = i by ring]; cases c i <;> rfl
  all_goals rw [show Q-2-(Q-2-i) = i by ring]

theorem Act.flip {Q : ℤ} {a b : Field} {hr hl : ℤ → Prop} (h : Act Q a b hr hl) :
    Act Q (a.flip Q) (b.flip Q) (fun i => hl (Q-1-i)) (fun i => hr (Q-1-i)) := by
  have b1 (i : ℤ) : Q-1-(Q-1-i) = i := by ring
  have k0 (i : ℤ) : Q-2-(Q-1-i) = i-1 := by ring
  have k1 (i : ℤ) : Q-2-(Q-1-i-1) = i := by ring
  have k2 (i : ℤ) : Q-2-(Q-1-i+1) = i-2 := by ring
  have k3 (i : ℤ) : Q-2-(Q-1-i-2) = i+1 := by ring
  have c0 (i : ℤ) : Q-1-(Q-1-i+1) = i-1 := by ring
  have c1 (i : ℤ) : Q-1-(Q-1-i-1) = i+1 := by ring
  have c2 (i : ℤ) : Q-1-(Q-1-i+2) = i-2 := by ring
  have c3 (i : ℤ) : Q-1-(Q-1-i-2) = i+2 := by ring
  have at' {c : Field} {i z} (h : c.cell i = some z) : (c.flip Q).cell (Q-1-i) = some ⟨z.lev,z.left,z.right⟩ := by
    simp [Field.flip,h]
  have le {c : Field} {i : ℤ} {n : ℕ} (h : ∀ w, c.cell i = some w → w.lev ≤ n) :
      ∀ w, (c.cell i).map (fun z => (⟨z.lev,z.left,z.right⟩ : Site)) = some w → w.lev ≤ n := by
    intro w hw
    obtain ⟨v,p,q⟩ := Option.map_eq_some_iff.mp hw
    subst q; exact h v p
  have none' {c : Field} {i : ℤ} : (c.cell i).map (fun z => (⟨z.lev,z.left,z.right⟩ : Site)) = none ↔ c.cell i = none :=
    Option.map_eq_none_iff
  cases h with
  | idle r l e k g t =>
    exact .idle (fun i => l _) (fun i => r _) (by simp only [Field.flip,e]) (by simp only [Field.flip,k])
      (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
  | markRight i z r l on e k g t =>
    exact .markLeft (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) (flip_field_update e) (by simp only [Field.flip,k])
      (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
  | markLeft i z r l on e k g t =>
    exact .markRight (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) (flip_field_update e) (by simp only [Field.flip,k])
      (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
  | clearRight i z r l on lk lo e k g t =>
    refine .clearLeft (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) ?_ ?_ (flip_field_update e)
      (by simp only [Field.flip,k]) (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
    · intro h; simpa only [Field.flip,k1] using lk (by omega)
    · simpa only [Field.flip,c1] using le lo
  | clearLeft i z r l on lk lo e k g t =>
    refine .clearRight (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) ?_ ?_ (flip_field_update e)
      (by simp only [Field.flip,k]) (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
    · intro h; simpa only [Field.flip,k0] using lk (by omega)
    · simpa only [Field.flip,c0] using le lo
  | release i z v r l on lk lk' lo lo' e k g t =>
    refine .release (Q-1-i) _ v (fun i => l _) (fun i => r _) (at' on) ?_ ?_ ?_ ?_ (flip_field_update e)
      (by simp only [Field.flip,k]) (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
    · intro h; simpa only [Field.flip,k0] using lk' (by omega)
    · intro h; simpa only [Field.flip,k1] using lk (by omega)
    · simpa only [Field.flip,c0] using le lo'
    · simpa only [Field.flip,c1] using le lo
  | die i z r l on op s1 s2 e other near near' k g t =>
    refine .die (Q-1-i) _ ?_ ?_ (at' on) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j h
      obtain ⟨p,q,w⟩ := l _ h
      refine ⟨by omega,fun u => q (none'.mp u),?_⟩
      simp only [Field.flip]; rwa [show Q-2-j = i by omega]
    · intro j h
      obtain ⟨p,q,w⟩ := r _ h
      refine ⟨by omega,fun u => q (none'.mp u),?_⟩
      simp only [Field.flip]; rwa [k0,← p]
    · rcases op with q|q
      · exact .inr ⟨by omega,by simpa only [Field.flip,k1] using q.2⟩
      · exact .inl ⟨by omega,by simpa only [Field.flip,k0] using q.2⟩
    · simp only [Field.flip,k0,k2,c0,c2]
      intro a1 a2 a3 z w hz hw
      obtain ⟨z',p,rfl⟩ := Option.map_eq_some_iff.mp hz
      obtain ⟨w',p',rfl⟩ := Option.map_eq_some_iff.mp hw
      exact s2 a1 a2 a3 z' w' p p'
    · simp only [Field.flip,k1,k3,c1,c3]
      intro a1 a2 a3 z w hz hw
      obtain ⟨z',p,rfl⟩ := Option.map_eq_some_iff.mp hz
      obtain ⟨w',p',rfl⟩ := Option.map_eq_some_iff.mp hw
      exact s1 a1 a2 a3 z' w' p p'
    · simp [Field.flip,e]
    · intro j j0 j1 j2
      simp only [Field.flip]; rw [other _ (by omega) (by omega) (by omega)]
    · simp only [Field.flip,c1]
      rcases near' with q|⟨q,w,p,x,y⟩
      · exact .inl (by rw [q])
      · exact .inr ⟨by simpa only [c1] using q,⟨w.lev,w.left,w.right⟩,by simp [p],x,by simp [y]⟩
    · simp only [Field.flip,c0]
      rcases near with q|⟨q,w,p,x,y⟩
      · exact .inl (by rw [q])
      · exact .inr ⟨by simpa only [c0] using q,⟨w.lev,w.left,w.right⟩,by simp [p],x,by simp [y]⟩
    · intro j; simp only [Field.flip,k]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
    · intro j; simp only [Field.flip,t]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
    · intro j; simp only [Field.flip,g]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
  | give i z r l on um um' lt rear free e new k gn g t =>
    refine .back (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) um' um lt (by simpa only [Field.flip,k0] using rear)
      (by simp only [Field.flip,c1,free]; rfl) ?_ (by simpa only [Field.flip,k1] using new) ?_
      (by simpa only [Field.flip,k1] using gn) ?_ (by simp only [Field.flip,t])
    · have := flip_field_update (Q := Q) e; rwa [show Q-1-(i+1) = Q-1-i-1 by ring] at this
    · intro j j1 j2; exact k _ (by omega) (by omega)
    · intro j j1; exact g _ (by omega)
  | back i z r l on um um' lt rear free e new k gn g t =>
    refine .give (Q-1-i) _ (fun i => l _) (fun i => r _) (at' on) um' um lt (by simpa only [Field.flip,k1] using rear)
      (by simp only [Field.flip,c0,free]; rfl) ?_ (by simpa only [Field.flip,k0] using new) ?_
      (by simpa only [Field.flip,k0] using gn) ?_ (by simp only [Field.flip,t])
    · have := flip_field_update (Q := Q) e; rwa [show Q-1-(i-1) = Q-1-i+1 by ring] at this
    · intro j j1 j2; exact k _ (by omega) (by omega)
    · intro j j1; exact g _ (by omega)
  | join i r l here up e k g t =>
    refine .join (Q-2-i) (fun i => l _) (fun i => r _) ?_ ?_ (by simp only [Field.flip,e]) ?_
      (by simp only [Field.flip,t]) (by simp only [Field.flip,g])
    · simp only [Field.flip,show Q-1-(Q-2-i) = i+1 by ring]; exact fun u => up (none'.mp u)
    · simp only [Field.flip,show Q-1-(Q-2-i+1) = i by ring]; exact fun u => here (none'.mp u)
    · intro j; simp only [Field.flip,k]
      constructor <;> rintro (x|x) <;> first | exact .inl x | exact .inr (by omega)

end
end Gacs.Paper.SteadyBirth.Erosion
