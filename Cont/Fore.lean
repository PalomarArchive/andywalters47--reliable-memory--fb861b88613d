module

public import Cont.Count

/-! Follow a gap forward. It goes on, or it closes with at most one free slot and the number of gaps falls. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {a c : Field} {hr hl : ℤ → Prop} {i j k : ℤ}

theorem gaps_same (h : Tidy Q a) (h' : Tidy Q c) (e : ∀ i, c.cell i ≠ none ↔ a.cell i ≠ none) (l : c.link = a.link) :
    gaps Q c = gaps Q a := by
  have e1 : cells Q c = cells Q a := by ext i; rw [mem_cells h,mem_cells h',e]
  have e2 : links Q c = links Q a := by ext i; rw [mem_links h,mem_links h',l]
  have e3 (i : ℤ) : (c.cell i = none) = (a.cell i = none) := propext (not_iff_not.mp (e i))
  unfold gaps ends
  simp only [e1,e2,e3]

theorem gaps_join (h : Tidy Q a) (h' : Tidy Q c) (e : c.cell = a.cell) (l : ∀ i, c.link i ↔ a.link i ∨ i = k) :
    gaps Q c+(if a.link k then 0 else 1) = gaps Q a := by
  have e1 : cells Q c = cells Q a := by ext i; rw [mem_cells h,mem_cells h',e]
  have e2 : links Q c = insert k (links Q a) := by ext i; rw [mem_links h',Finset.mem_insert,mem_links h,l,or_comm]
  unfold gaps ends
  simp only [e1,e2,e]
  by_cases g : a.link k
  · rw [Finset.insert_eq_of_mem ((mem_links h).mpr g)]; simp [g]
  · rw [Finset.card_insert_of_notMem (fun q => g ((mem_links h).mp q))]; rw [ite_eq_right g]; push_cast; ring

/-- The number of links which are lost with a cell. -/
def held (a : Field) (k : ℤ) : ℤ := (if a.link k then 1 else 0)+(if a.link (k-1) then 1 else 0)

theorem gaps_loss (h : Tidy Q a) (h' : Tidy Q c) (on : a.cell k ≠ none) (off : c.cell k = none)
    (e : ∀ i, i ≠ k → (c.cell i ≠ none ↔ a.cell i ≠ none)) (l : ∀ i, c.link i ↔ a.link i ∧ i ≠ k ∧ i ≠ k-1) :
    gaps Q c = gaps Q a-1+held a k+(if k = 0 then 1 else 0)+(if k = Q-1 then 1 else 0) := by
  have e1 : cells Q c = (cells Q a).erase k := by
    ext i; rw [mem_cells h',Finset.mem_erase,mem_cells h]
    by_cases g : i = k
    · subst g; simp [off]
    · simp [g,e i g]
  have e2 : links Q c = ((links Q a).erase k).erase (k-1) := by
    ext i; rw [mem_links h',Finset.mem_erase,Finset.mem_erase,mem_links h,l]; tauto
  have k0 := h.low k on
  have kQ := h.high k on
  have c1 := Finset.card_erase_add_one ((mem_cells h).mpr on)
  have c2 : ((((links Q a).erase k).erase (k-1)).card:ℤ)+held a k = (links Q a).card := by
    have m1 : k-1 ∈ (links Q a).erase k ↔ a.link (k-1) := by rw [Finset.mem_erase,mem_links h]; simp
    have m2 : k ∈ links Q a ↔ a.link k := mem_links h
    unfold held
    by_cases g : a.link k <;> by_cases g' : a.link (k-1)
    · have x := Finset.card_erase_add_one (m1.mpr g'); have y := Finset.card_erase_add_one (m2.mpr g)
      simp only [g,g',ite_true]; omega
    · rw [Finset.erase_eq_of_notMem (fun q => g' (m1.mp q))]; have y := Finset.card_erase_add_one (m2.mpr g)
      simp only [g,g',ite_true,ite_false]; omega
    · have x := Finset.card_erase_add_one (m1.mpr g'); have y := Finset.erase_eq_of_notMem (fun q => g (m2.mp q))
      rw [y] at x ⊢
      simp only [g,g',ite_true,ite_false]; omega
    · rw [Finset.erase_eq_of_notMem (fun q => g' (m1.mp q)),Finset.erase_eq_of_notMem (fun q => g (m2.mp q))]
      simp only [g,g',ite_false]; omega
  have c3 : (ends Q c:ℤ) = ends Q a+(if k = 0 then 1 else 0)+(if k = Q-1 then 1 else 0) := by
    have z (m : ℤ) : ((if c.cell m = none then 1 else 0 : ℕ):ℤ) = ((if a.cell m = none then 1 else 0 : ℕ):ℤ)+(if k = m then 1 else 0) := by
      by_cases g : m = k
      · subst g; simp [off,on]
      · have := not_iff_not.mp (e m g)
        simp [this,Ne.symm g]
    unfold ends; push_cast [z] at *
    have z0 := z 0; have z1 := z (Q-1)
    rw [z0,z1]; ring
  unfold gaps
  rw [e1,e2,c3]
  omega

theorem gaps_birth (h : Tidy Q a) (h' : Tidy Q c) (off : a.cell k = none) (on : c.cell k ≠ none)
    (e : ∀ i, i ≠ k → (c.cell i ≠ none ↔ a.cell i ≠ none)) (l : ∀ i, i ≠ k → i ≠ k-1 → (c.link i ↔ a.link i)) :
    gaps Q a = gaps Q c-1+held c k+(if k = 0 then 1 else 0)+(if k = Q-1 then 1 else 0) := by
  refine gaps_loss h' h on off (fun i q => (e i q).symm) fun i => ?_
  have n1 : ¬a.link k := fun q => h.left _ q off
  have n2 : ¬a.link (k-1) := fun q => h.right _ q (by simpa using off)
  constructor
  · intro q
    have x : i ≠ k := by rintro rfl; exact n1 q
    have y : i ≠ k-1 := by rintro rfl; exact n2 q
    exact ⟨(l i x y).mpr q,x,y⟩
  · rintro ⟨q,x,y⟩; exact (l i x y).mp q

/-- Two names of one gap. -/
structure Gauge (Q : ℤ) (a : Field) (i j : ℤ) : Prop where
  low : 0 ≤ j
  high : j < Q-1
  before : ¬a.link j
  free : ∀ m, min i j < m → m ≤ max i j → a.cell m = none

/-- A gap with at most one free slot. The slots -1 and Q stand for the true ends. -/
def Shut (Q : ℤ) (a : Field) (i : ℤ) : Prop :=
  ∃ l r, -1 ≤ l ∧ l ≤ i ∧ i < r ∧ r ≤ Q ∧ r ≤ l+2 ∧ (0 ≤ l → a.cell l ≠ none) ∧ (r < Q → a.cell r ≠ none) ∧
    ∀ m, l < m → m < r → a.cell m = none

theorem update_on {k m : ℤ} {v : Site} (e : c.cell = Function.update a.cell k (some v)) (h : m ≠ k) :
    c.cell m ≠ none ↔ a.cell m ≠ none := by rw [e,Function.update_of_ne h]

theorem update_same {k : ℤ} {v z : Site} (e : c.cell = Function.update a.cell k (some v)) (on : a.cell k = some z) (m : ℤ) :
    c.cell m ≠ none ↔ a.cell m ≠ none := by
  by_cases h : m = k
  · subst h; simp [e,on]
  · exact update_on e h

theorem Act.fore (st : Act Q a c hr hl) (h : Tidy Q a) (h' : Tidy Q c) (i0 : 0 ≤ i) (iQ : i < Q-1) (br : ¬a.link i) :
    ((∃ i' j, Gauge Q a i i' ∧ Pick Q a c i' j) ∧ gaps Q c ≤ gaps Q a) ∨ (Shut Q a i ∧ gaps Q c+1 ≤ gaps Q a) := by
  have g0 : Gauge Q a i i := ⟨i0,iQ,br,fun m x y => by simp at x y; omega⟩
  have stay (n : ¬c.link i) : ∃ i' j, Gauge Q a i i' ∧ Pick Q a c i' j := ⟨i,i,g0,i0,iQ,i0,iQ,br,n,.inl rfl⟩
  have one {b : Field} {m : ℤ} (g : b.link m ∨ b.link (m-1)) : 1 ≤ held b m := by
    unfold held; rcases g with g|g <;> simp only [g,ite_true] <;> split <;> omega
  cases st with
  | idle _ _ e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (fun m => by rw [e]) l).le⟩
  | markRight _ _ _ _ on e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (update_same e on) l).le⟩
  | markLeft _ _ _ _ on e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (update_same e on) l).le⟩
  | clearRight _ _ _ _ on _ _ e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (update_same e on) l).le⟩
  | clearLeft _ _ _ _ on _ _ e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (update_same e on) l).le⟩
  | release _ _ _ _ _ on _ _ _ _ e l _ _ => exact .inl ⟨stay (by rwa [l]),(gaps_same h h' (update_same e on) l).le⟩
  | die k z _ _ on op _ _ off far e1 e2 l _ _ =>
    refine .inl ⟨stay fun q => br ((l i).mp q).1,?_⟩
    have same (m : ℤ) (mk : m ≠ k) : c.cell m ≠ none ↔ a.cell m ≠ none := by
      by_cases m1 : m = k-1
      · subst m1
        rcases e1 with q|⟨_,w,p,_,q⟩
        · rw [q]
        · simp [p,q]
      by_cases m2 : m = k+1
      · subst m2
        rcases e2 with q|⟨_,w,p,_,q⟩
        · rw [q]
        · simp [p,q]
      · rw [far m mk m1 m2]
    have on' : a.cell k ≠ none := by simp [on]
    have := gaps_loss h h' on' off same l
    have lo : k = 0 → ¬a.link (k-1) := fun q p => by have := h.low _ (h.left _ p); omega
    have hi : k = Q-1 → ¬a.link k := fun q p => by have := h.high _ (h.right _ p); omega
    unfold held at this
    rcases op with ⟨x,y⟩|⟨x,y⟩
    · rw [ite_eq_right y,ite_eq_right (by omega : ¬k = Q-1)] at this
      by_cases k0 : k = 0
      · rw [ite_eq_right (lo k0),ite_eq_left k0] at this; omega
      · rw [ite_eq_right k0] at this; split at this <;> omega
    · rw [ite_eq_right y,ite_eq_right (by omega : ¬k = 0)] at this
      by_cases k0 : k = Q-1
      · rw [ite_eq_right (hi k0),ite_eq_left k0] at this; omega
      · rw [ite_eq_right k0] at this; split at this <;> omega
  | give k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have cnt := gaps_birth (k := k+1) h h' free (by simp [e]) (fun m q => update_on e q)
      (fun m p q => l m (by simpa using q) p)
    have hh : 1 ≤ held c (k+1) := one (.inr (by simpa using new))
    have small : gaps Q c ≤ gaps Q a := by split at cnt <;> split at cnt <;> omega
    by_cases far : i ≠ k ∧ i ≠ k+1
    · exact .inl ⟨stay (mt (l i far.1 far.2).mp br),small⟩
    have near : i = k ∨ i = k+1 := by omega
    have k1Q := h'.high (k+1) (by simp [e])
    have on' : a.cell k ≠ none := by simp [on]
    have k0 := h.low k on'
    by_cases both : c.link (k+1)
    · have on2 : a.cell (k+2) ≠ none := by
        have := h'.right _ both
        rw [show k+1+1 = k+2 by ring] at this
        exact (update_on e (by omega)).mp this
      refine .inr ⟨⟨k,k+2,by omega,by omega,by omega,by have := h.high _ on2; omega,le_rfl,fun _ => on',fun _ => on2,
        fun m p q => by rwa [show m = k+1 by omega]⟩,?_⟩
      have : held c (k+1) = 2 := by unfold held; simp [both,new]
      split at cnt <;> split at cnt <;> omega
    by_cases last : k+1 < Q-1
    · refine .inl ⟨⟨k+1,k+1,⟨by omega,last,fun q => h.left _ q free,fun m p q => ?_⟩,
        by omega,last,by omega,last,fun q => h.left _ q free,both,.inl rfl⟩,small⟩
      rwa [show m = k+1 by omega]
    · refine .inr ⟨⟨k,k+2,by omega,by omega,by omega,by omega,le_rfl,fun _ => on',fun q => by omega,
        fun m p q => by rwa [show m = k+1 by omega]⟩,?_⟩
      rw [ite_eq_left (by omega : k+1 = Q-1)] at cnt
      split at cnt <;> omega
  | back k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have cnt := gaps_birth (k := k-1) h h' free (by simp [e]) (fun m q => update_on e q)
      (fun m p q => l m p (by omega))
    have hh : 1 ≤ held c (k-1) := one (.inl new)
    have small : gaps Q c ≤ gaps Q a := by split at cnt <;> split at cnt <;> omega
    by_cases far : i ≠ k-1 ∧ i ≠ k-2
    · exact .inl ⟨stay (mt (l i far.1 far.2).mp br),small⟩
    have near : i = k-1 ∨ i = k-2 := by omega
    have k1 := h'.low (k-1) (by simp [e])
    have on' : a.cell k ≠ none := by simp [on]
    have kQ := h.high k on'
    by_cases both : c.link (k-2)
    · have on2 : a.cell (k-2) ≠ none := (update_on e (by omega)).mp (h'.left _ both)
      refine .inr ⟨⟨k-2,k,by have := h.low _ on2; omega,by omega,by omega,by omega,by omega,fun _ => on2,fun _ => on',
        fun m p q => by rwa [show m = k-1 by omega]⟩,?_⟩
      have : held c (k-1) = 2 := by unfold held; simp [show k-1-1 = k-2 by ring,both,new]
      split at cnt <;> split at cnt <;> omega
    by_cases last : 0 ≤ k-2
    · have off2 : ¬a.link (k-2) := fun q => h.right _ q (by rwa [show k-2+1 = k-1 by ring])
      refine .inl ⟨⟨k-2,k-2,⟨last,by omega,off2,fun m p q => ?_⟩,last,by omega,last,by omega,off2,both,.inl rfl⟩,small⟩
      rwa [show m = k-1 by omega]
    · refine .inr ⟨⟨k-2,k,by omega,by omega,by omega,by omega,by omega,fun q => by omega,fun _ => on',
        fun m p q => by rwa [show m = k-1 by omega]⟩,?_⟩
      rw [ite_eq_left (by omega : k-1 = 0)] at cnt
      split at cnt <;> omega
  | join k _ _ on on' e l _ _ =>
    have cnt := gaps_join h h' e l
    by_cases ik : i = k
    · subst ik
      rw [ite_eq_right br] at cnt
      exact .inr ⟨⟨i,i+1,by omega,le_rfl,by omega,by omega,by omega,fun _ => on,fun _ => on',fun m p q => by omega⟩,by omega⟩
    · exact .inl ⟨stay fun q => ((l i).mp q).elim br ik,by split at cnt <;> omega⟩

/-- Cells minus links. -/
def mass (Q : ℤ) (a : Field) : ℤ := gaps Q a-ends Q a

/-- No event raises the number of pieces. -/
theorem Act.mass (st : Act Q a c hr hl) (h : Tidy Q a) (h' : Tidy Q c) : mass Q c ≤ mass Q a := by
  have le_one {b : Field} {m : ℤ} (g : ¬b.link m ∨ ¬b.link (m-1)) : held b m ≤ 1 := by
    unfold held; rcases g with g|g <;> simp only [g,ite_false] <;> split <;> omega
  have one {b : Field} {m : ℤ} (g : b.link m ∨ b.link (m-1)) : 1 ≤ held b m := by
    unfold held; rcases g with g|g <;> simp only [g,ite_true] <;> split <;> omega
  have eq (e : ∀ i, c.cell i ≠ none ↔ a.cell i ≠ none) (l : c.link = a.link) : Erosion.mass Q c ≤ Erosion.mass Q a := by
    have e3 (i : ℤ) : (c.cell i = none) = (a.cell i = none) := propext (not_iff_not.mp (e i))
    unfold Erosion.mass
    rw [gaps_same h h' e l]
    unfold ends; simp only [e3]; exact le_rfl
  have swing {b b' : Field} {k : ℤ} (on : b.cell k ≠ none) (off : b'.cell k = none)
      (e : ∀ i, i ≠ k → (b'.cell i ≠ none ↔ b.cell i ≠ none)) :
      (ends Q b':ℤ) = ends Q b+(if k = 0 then 1 else 0)+(if k = Q-1 then 1 else 0) := by
    have z (m : ℤ) : ((if b'.cell m = none then 1 else 0 : ℕ):ℤ) = ((if b.cell m = none then 1 else 0 : ℕ):ℤ)+(if k = m then 1 else 0) := by
      by_cases g : m = k
      · subst g; simp [off,on]
      · have := not_iff_not.mp (e m g)
        simp [this,Ne.symm g]
    unfold ends
    rw [Nat.cast_add,Nat.cast_add,z 0,z (Q-1)]; ring
  cases st with
  | idle _ _ e l _ _ => exact eq (fun m => by rw [e]) l
  | markRight _ _ _ _ on e l _ _ => exact eq (update_same e on) l
  | markLeft _ _ _ _ on e l _ _ => exact eq (update_same e on) l
  | clearRight _ _ _ _ on _ _ e l _ _ => exact eq (update_same e on) l
  | clearLeft _ _ _ _ on _ _ e l _ _ => exact eq (update_same e on) l
  | release _ _ _ _ _ on _ _ _ _ e l _ _ => exact eq (update_same e on) l
  | die k z _ _ on op _ _ off far e1 e2 l _ _ =>
    have same (m : ℤ) (mk : m ≠ k) : c.cell m ≠ none ↔ a.cell m ≠ none := by
      by_cases m1 : m = k-1
      · subst m1
        rcases e1 with q|⟨_,w,p,_,q⟩
        · rw [q]
        · simp [p,q]
      by_cases m2 : m = k+1
      · subst m2
        rcases e2 with q|⟨_,w,p,_,q⟩
        · rw [q]
        · simp [p,q]
      · rw [far m mk m1 m2]
    have on' : a.cell k ≠ none := by simp [on]
    have x := gaps_loss h h' on' off same l
    have y := swing on' off same
    have := le_one (op.imp And.right And.right)
    unfold Erosion.mass; omega
  | give k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have x := gaps_birth (k := k+1) h h' free (by simp [e]) (fun m q => update_on e q)
      (fun m p q => l m (by simpa using q) p)
    have y := swing (b := c) (b' := a) (k := k+1) (by simp [e]) free (fun m q => (update_on e q).symm)
    have : 1 ≤ held c (k+1) := one (.inr (by simpa using new))
    unfold Erosion.mass; omega
  | back k z _ _ on _ _ _ _ free e new l _ _ _ =>
    have x := gaps_birth (k := k-1) h h' free (by simp [e]) (fun m q => update_on e q)
      (fun m p q => l m p (by omega))
    have y := swing (b := c) (b' := a) (k := k-1) (by simp [e]) free (fun m q => (update_on e q).symm)
    have : 1 ≤ held c (k-1) := one (.inl new)
    unfold Erosion.mass; omega
  | join k _ _ _ _ e l _ _ =>
    have x := gaps_join h h' e l
    have y : ends Q c = ends Q a := by unfold ends; rw [e]
    unfold Erosion.mass; rw [y]; split at x <;> omega

end
end Gacs.Paper.SteadyBirth.Erosion
