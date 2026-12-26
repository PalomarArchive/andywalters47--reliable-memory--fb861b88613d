module

public import Cont.Wear

/-! The two odd events of a real row: a linked cell is taken out, and a cell without a rear gives. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {a c : Field} {i j k : ℤ}

theorem near_of {x y : Row} (p : ℤ) (on : ∀ m, y.cell m ≠ none → ∃ q, m-1 ≤ q ∧ x.cell q ≠ none)
    (st : ∀ m, y.cell m ≠ none → ¬y.link (m-1) → m = p ∨ (x.cell m ≠ none ∧ ¬x.link (m-1))) : Near Q x y := by
  refine ⟨?_,fun e _ clear m em => ?_⟩
  · have sub : starts y Q ⊆ insert p (starts x Q) := fun m hm => by
      obtain ⟨a,b,c⟩ := mem_starts.mp hm
      rcases st m b c with q|q
      · exact Finset.mem_insert.mpr (.inl q)
      · exact Finset.mem_insert.mpr (.inr (mem_starts.mpr ⟨a,q⟩))
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · by_contra q
    obtain ⟨s,ms,o⟩ := on m q
    exact o (clear s (by omega))

/-- Gifts may be forgotten. -/
theorem forget_odd (e : c.cell = a.cell) (l : c.link = a.link) : Odd Q a c := by
  have g : gaps Q c = gaps Q a := by unfold gaps cells links ends; rw [e,l]
  refine ⟨by omega,fun i i0 iQ br => .inl ⟨i,i,⟨i0,iQ,br,fun m x y => by simp at x y; omega⟩,i0,iQ,by rwa [l],?_,?_⟩⟩
  · refine near_of 0 (fun m o => ⟨m,by omega,?_⟩) fun m o n => .inr ⟨?_,?_⟩
    · rw [part_on] at o ⊢; rwa [e] at o
    · rw [part_on] at o ⊢; rwa [e] at o
    · rw [part_link] at n ⊢; rwa [l] at n
  · have e' : (c.flip Q).cell = (a.flip Q).cell := by unfold Field.flip; rw [e]
    have l' : (c.flip Q).link = (a.flip Q).link := by unfold Field.flip; rw [l]
    refine near_of 0 (fun m o => ⟨m,by omega,?_⟩) fun m o n => .inr ⟨?_,?_⟩
    · rw [part_on] at o ⊢; rwa [e'] at o
    · rw [part_on] at o ⊢; rwa [e'] at o
    · rw [part_link] at n ⊢; rwa [l'] at n

/-- A cell is taken out with its links. -/
theorem cut_odd (h : Tidy Q a) (h' : Tidy Q c) (on : a.cell k ≠ none) (off : c.cell k = none)
    (e : ∀ i, i ≠ k → (c.cell i ≠ none ↔ a.cell i ≠ none)) (l : ∀ i, c.link i ↔ a.link i ∧ i ≠ k ∧ i ≠ k-1) : Odd Q a c := by
  have sub (m : ℤ) (o : c.cell m ≠ none) : a.cell m ≠ none := by
    by_cases g : m = k
    · subst g; exact absurd off o
    · exact (e m g).mp o
  refine ⟨?_,fun i i0 iQ br => .inl ⟨i,i,⟨i0,iQ,br,fun m x y => by simp at x y; omega⟩,i0,iQ,fun q => br ((l i).mp q).1,?_,?_⟩⟩
  · have := gaps_loss h h' on off e l
    have lo : k = 0 → ¬a.link (k-1) := fun q p => by have := h.low _ (h.left _ p); omega
    have hi : k = Q-1 → ¬a.link k := fun q p => by have := h.high _ (h.right _ p); omega
    unfold held at this
    by_cases k0 : k = 0
    · rw [ite_eq_right (lo k0)] at this
      split_ifs at this <;> omega
    · rw [ite_eq_right k0] at this
      split_ifs at this <;> omega
  · refine near_of (k+1) (fun m o => ⟨m,by omega,?_⟩) fun m o n => ?_
    · obtain ⟨x,y⟩ := part_on.mp o; exact part_on.mpr ⟨x,sub m y⟩
    · obtain ⟨x,y⟩ := part_on.mp o
      by_cases g : m = k+1
      · exact .inl g
      exact .inr ⟨part_on.mpr ⟨x,sub m y⟩,fun q => n ⟨(l _).mpr ⟨q.1,by omega,fun z => y (by
        rw [show m = k by omega]; exact off)⟩,q.2⟩⟩
  · refine near_of (Q-1-(k-1)) (fun m o => ⟨m,by omega,?_⟩) fun m o n => ?_
    · obtain ⟨x,y⟩ := part_on.mp o
      exact part_on.mpr ⟨x,by simpa [Field.flip] using sub _ (by simpa [Field.flip] using y)⟩
    · obtain ⟨x,y⟩ := part_on.mp o
      have y : c.cell (Q-1-m) ≠ none := by simpa [Field.flip] using y
      by_cases g : m = Q-1-(k-1)
      · exact .inl g
      refine .inr ⟨part_on.mpr ⟨x,by simpa [Field.flip] using sub _ y⟩,fun q => n ⟨(l _).mpr ⟨q.1,?_,by omega⟩,q.2⟩⟩
      intro z
      have : Q-1-m = k := by omega
      rw [this] at y; exact y off

/-- A cell gives to the right, whatever stands behind it. -/
theorem sprout_odd (h : Tidy Q a) (h' : Tidy Q c) (on : a.cell k ≠ none) (free : a.cell (k+1) = none)
    (new : c.cell (k+1) ≠ none) (e : ∀ i, i ≠ k+1 → (c.cell i ≠ none ↔ a.cell i ≠ none)) (lk : c.link k)
    (l : ∀ i, i ≠ k → i ≠ k+1 → (c.link i ↔ a.link i)) : Odd Q a c := by
  have cnt := gaps_birth (k := k+1) h h' free new e (fun m p q => l m (by simpa using q) p)
  have swing (m : ℤ) : ((if a.cell m = none then 1 else 0 : ℕ):ℤ) = ((if c.cell m = none then 1 else 0 : ℕ):ℤ)+(if k+1 = m then 1 else 0) := by
    by_cases g : m = k+1
    · subst g; simp [free,new]
    · have := not_iff_not.mp (e m g)
      simp [this,Ne.symm g]
  have en : (ends Q a:ℤ) = ends Q c+(if k+1 = 0 then 1 else 0)+(if k+1 = Q-1 then 1 else 0) := by
    unfold ends; rw [Nat.cast_add,Nat.cast_add,swing 0,swing (Q-1)]; ring
  have hh : 1 ≤ held c (k+1) := by
    unfold held; rw [show k+1-1 = k by ring,ite_eq_left lk]; split <;> omega
  have small : gaps Q c ≤ gaps Q a := by split at cnt <;> split at cnt <;> omega
  have ms : mass Q c ≤ mass Q a := by unfold mass; omega
  have k0 := h.low k on
  have k1Q := h'.high (k+1) new
  have n1 : ¬a.link (k+1) := fun q => h.left _ q free
  refine ⟨by omega,fun i i0 iQ br => ?_⟩
  -- the sides of a gap which goes on
  have sides (j : ℤ) (jk : j ≠ k) : Near Q (part a j) (part c j) ∧ Near Q (part (a.flip Q) (Q-2-j)) (part (c.flip Q) (Q-2-j)) := by
    constructor
    · refine near_of 0 (fun m o => ?_) fun m o n => .inr ?_
      · obtain ⟨x,y⟩ := part_on.mp o
        by_cases g : m = k+1
        · exact ⟨k,by omega,part_on.mpr ⟨by omega,on⟩⟩
        · exact ⟨m,by omega,part_on.mpr ⟨x,(e m g).mp y⟩⟩
      · obtain ⟨x,y⟩ := part_on.mp o
        have g : m ≠ k+1 := by
          rintro rfl
          exact n (by rw [part_link,show k+1-1 = k by ring]; exact ⟨lk,by omega⟩)
        refine ⟨part_on.mpr ⟨x,(e m g).mp y⟩,fun q => n ⟨?_,q.2⟩⟩
        by_cases g' : m-1 = k+1
        · exact absurd (g' ▸ q.1) n1
        · exact (l _ (by omega) g').mpr q.1
    · refine near_of (Q-1-(k+1)) (fun m o => ?_) fun m o n => ?_
      · obtain ⟨x,y⟩ := part_on.mp o
        have y : c.cell (Q-1-m) ≠ none := by simpa [Field.flip] using y
        by_cases g : Q-1-m = k+1
        · exact ⟨Q-1-k,by omega,part_on.mpr ⟨by omega,by simpa [Field.flip] using on⟩⟩
        · exact ⟨m,by omega,part_on.mpr ⟨x,by simpa [Field.flip] using (e _ g).mp y⟩⟩
      · obtain ⟨x,y⟩ := part_on.mp o
        have y : c.cell (Q-1-m) ≠ none := by simpa [Field.flip] using y
        by_cases g : Q-1-m = k+1
        · exact .inl (by omega)
        refine .inr ⟨part_on.mpr ⟨x,by simpa [Field.flip] using (e _ g).mp y⟩,fun q => n ⟨?_,q.2⟩⟩
        have q : a.link (Q-2-(m-1)) := q.1
        change c.link (Q-2-(m-1))
        by_cases g1 : Q-2-(m-1) = k
        · rw [g1]; exact lk
        by_cases g2 : Q-2-(m-1) = k+1
        · exact absurd (g2 ▸ q) n1
        · exact (l _ g1 g2).mpr q
  by_cases far : i ≠ k ∧ i ≠ k+1
  · exact .inl ⟨i,i,⟨i0,iQ,br,fun m x y => by simp at x y; omega⟩,i0,iQ,mt (l i far.1 far.2).mp br,sides i far.1⟩
  have near : i = k ∨ i = k+1 := by omega
  by_cases both : c.link (k+1)
  · have on2 : a.cell (k+2) ≠ none := by
      have := h'.right _ both
      rw [show k+1+1 = k+2 by ring] at this
      exact (e _ (by omega)).mp this
    refine .inr ⟨⟨k,k+2,by omega,by omega,by omega,by have := h.high _ on2; omega,le_rfl,fun _ => on,fun _ => on2,
      fun m p q => by rwa [show m = k+1 by omega]⟩,?_,ms⟩
    have : held c (k+1) = 2 := by unfold held; simp [both,lk]
    split at cnt <;> split at cnt <;> omega
  by_cases last : k+1 < Q-1
  · refine .inl ⟨k+1,k+1,⟨by omega,last,n1,fun m p q => ?_⟩,by omega,last,both,sides _ (by omega)⟩
    rwa [show m = k+1 by omega]
  · refine .inr ⟨⟨k,k+2,by omega,by omega,by omega,by omega,le_rfl,fun _ => on,fun q => by omega,
      fun m p q => by rwa [show m = k+1 by omega]⟩,?_,ms⟩
    rw [ite_eq_left (by omega : k+1 = Q-1)] at cnt
    split at cnt <;> omega

theorem flip_cells (a : Field) (Q : ℤ) : (cells Q (a.flip Q)).card = (cells Q a).card := by
  have e (k : ℤ) : (a.flip Q).cell k ≠ none ↔ a.cell (Q-1-k) ≠ none := by simp [Field.flip]
  refine Finset.card_bij (fun k _ => Q-1-k) (fun k hk => ?_) (fun k _ m _ q => by have : Q-1-k = Q-1-m := q; omega) fun k hk => ?_
  · rw [cells,Finset.mem_filter,Finset.mem_Ico] at hk ⊢
    exact ⟨by omega,(e k).mp hk.2⟩
  · rw [cells,Finset.mem_filter,Finset.mem_Ico] at hk
    refine ⟨Q-1-k,?_,by ring⟩
    rw [cells,Finset.mem_filter,Finset.mem_Ico]
    exact ⟨by omega,(e _).mpr (by rw [show Q-1-(Q-1-k) = k by ring]; exact hk.2)⟩

theorem flip_links (h : Tidy Q a) : (links Q (a.flip Q)).card = (links Q a).card := by
  refine Finset.card_bij (fun k _ => Q-2-k) (fun k hk => ?_) (fun k _ m _ q => by have : Q-2-k = Q-2-m := q; omega) fun k hk => ?_
  · rw [mem_links h.flip] at hk
    rw [mem_links h]; exact hk
  · rw [mem_links h] at hk
    refine ⟨Q-2-k,?_,by ring⟩
    rw [mem_links h.flip]
    simpa only [Field.flip,show Q-2-(Q-2-k) = k by ring] using hk

theorem flip_ends (a : Field) (Q : ℤ) : ends Q (a.flip Q) = ends Q a := by
  unfold ends
  simp only [Field.flip,Option.map_eq_none_iff,sub_zero,sub_self]
  exact add_comm _ _

theorem Shut.flip (s : Shut Q a i) : Shut Q (a.flip Q) (Q-2-i) := by
  obtain ⟨l,r,l1,li,ir,rQ,rl,onl,onr,free⟩ := s
  refine ⟨Q-1-r,Q-1-l,by omega,by omega,by omega,by omega,by omega,fun q => ?_,fun q => ?_,fun m p q => ?_⟩
  · simpa [Field.flip] using onr (by omega)
  · simpa [Field.flip] using onl (by omega)
  · simp only [Field.flip,Option.map_eq_none_iff]; exact free _ (by omega) (by omega)

/-- The mirror image of an odd event is odd. -/
theorem Odd.flip (h : Tidy Q a) (h' : Tidy Q c) (o : Odd Q a c) : Odd Q (a.flip Q) (c.flip Q) := by
  have r (i : ℤ) : Q-2-(Q-2-i) = i := by ring
  have g1 {b : Field} (t : Tidy Q b) : gaps Q (b.flip Q) = gaps Q b := by
    unfold gaps; rw [flip_cells,flip_links t,flip_ends]
  have g2 {b : Field} (t : Tidy Q b) : mass Q (b.flip Q) = mass Q b := by
    unfold mass; rw [g1 t,flip_ends]
  refine ⟨by rw [g1 h,g1 h']; exact o.more,fun i i0 iQ br => ?_⟩
  rcases o.way (Q-2-i) (by omega) (by omega) br with ⟨i',j,g,j0,jQ,jb,n1,n2⟩|⟨s,x,y⟩
  · refine .inl ⟨Q-2-i',Q-2-j,by simpa only [r] using g.flip,by omega,by omega,by simpa only [Field.flip,r] using jb,n2,?_⟩
    simpa only [flip_flip,r] using n1
  · exact .inr ⟨by simpa only [r] using s.flip,by rwa [g1 h,g1 h'],by rwa [g2 h,g2 h']⟩

/-- A cell gives to the left, whatever stands behind it. -/
theorem sprout_odd' (h : Tidy Q a) (h' : Tidy Q c) (on : a.cell k ≠ none) (free : a.cell (k-1) = none)
    (new : c.cell (k-1) ≠ none) (e : ∀ i, i ≠ k-1 → (c.cell i ≠ none ↔ a.cell i ≠ none)) (lk : c.link (k-1))
    (l : ∀ i, i ≠ k-1 → i ≠ k-2 → (c.link i ↔ a.link i)) : Odd Q a c := by
  have on' {b : Field} (i : ℤ) : (b.flip Q).cell i ≠ none ↔ b.cell (Q-1-i) ≠ none := by simp [Field.flip]
  have e1 : Q-1-(Q-1-k) = k := by ring
  have e2 : Q-1-(Q-1-k+1) = k-1 := by ring
  have := sprout_odd (k := Q-1-k) h.flip h'.flip ((on' _).mpr (by rwa [e1]))
    (by simp only [Field.flip,e2,free,Option.map_none]) ((on' _).mpr (by rwa [e2]))
    (fun i q => by rw [on',on']; exact e _ (by omega))
    (by change c.link (Q-2-(Q-1-k)); rwa [show Q-2-(Q-1-k) = k-1 by ring])
    (fun i q q' => l _ (by omega) (by omega))
  simpa only [flip_flip] using this.flip h.flip h'.flip

def Full (Q : ℤ) (a : Field) : Prop := ∀ i, 0 ≤ i → i < Q-1 → a.link i
def Bare (a : Field) : Prop := ∀ i, a.cell i = none

variable {hr hl : ℤ → Prop}

theorem Act.bare (st : Act Q a c hr hl) (h : Bare a) : Bare c := by
  cases st with
  | idle _ _ e _ _ _ => exact fun i => by rw [e]; exact h i
  | markRight k _ _ _ on _ _ _ _ => rw [h k] at on; cases on
  | markLeft k _ _ _ on _ _ _ _ => rw [h k] at on; cases on
  | clearRight k _ _ _ on _ _ _ _ _ _ => rw [h k] at on; cases on
  | clearLeft k _ _ _ on _ _ _ _ _ _ => rw [h k] at on; cases on
  | release k _ _ _ _ on _ _ _ _ _ _ _ _ => rw [h k] at on; cases on
  | die k z _ _ on op _ _ off far e1 e2 l _ _ => rw [h k] at on; cases on
  | give k z _ _ on _ _ _ _ free e new l _ _ _ => rw [h k] at on; cases on
  | back k z _ _ on _ _ _ _ free e new l _ _ _ => rw [h k] at on; cases on
  | join k _ _ on _ _ _ _ _ => exact absurd (h k) on

theorem Act.full (st : Act Q a c hr hl) (td : Tidy Q a) (td' : Tidy Q c) (h : Full Q a) : Full Q c := by
  cases st with
  | idle _ _ e l _ _ => rw [Full,l]; exact h
  | markRight _ _ _ _ on e l _ _ => rw [Full,l]; exact h
  | markLeft _ _ _ _ on e l _ _ => rw [Full,l]; exact h
  | clearRight _ _ _ _ on _ _ e l _ _ => rw [Full,l]; exact h
  | clearLeft _ _ _ _ on _ _ e l _ _ => rw [Full,l]; exact h
  | release _ _ _ _ _ on _ _ _ _ e l _ _ => rw [Full,l]; exact h
  | die k z _ _ on op _ _ off far e1 e2 l _ _ =>
    have on' : a.cell k ≠ none := by simp [on]
    have := td.low k on'; have := td.high k on'
    rcases op with ⟨x,y⟩|⟨x,y⟩
    · exact absurd (h k (by omega) x) y
    · exact absurd (h (k-1) (by omega) (by omega)) y
  | give k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have := td.low k (by simp [on]); have := td'.high (k+1) (by simp [e])
    exact absurd free (td.right k (h k (by omega) (by omega)))
  | back k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have := td.high k (by simp [on]); have := td'.low (k-1) (by simp [e])
    exact absurd free (td.left (k-1) (h (k-1) (by omega) (by omega)))
  | join k _ _ on on' e l _ _ => exact fun i p q => (l i).mpr (.inl (h i p q))

end
end Gacs.Paper.SteadyBirth.Erosion
