module

public import Cont.Field
public import Cont.Whole

/-! Follow a break one event back through a whole row with last moment contacts. The part on each side of the moving
break is a side of `Duel`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {a c : Field} {hr hl : ℤ → Prop} {i j : ℤ}

def part (a : Field) (i : ℤ) : Row := upto a.view i

theorem part_cell (a : Field) (i k : ℤ) :
    (part a i).cell k = if k ≤ i then (a.cell k).map fun z => ⟨z.lev,z.right⟩ else none := rfl
theorem part_link (a : Field) (i k : ℤ) : (part a i).link k ↔ a.link k ∧ k < i := Iff.rfl
theorem part_gave (a : Field) (i k : ℤ) : (part a i).gave k ↔ a.gave k ∧ k < i := Iff.rfl

theorem part_on {k : ℤ} : (part a i).cell k ≠ none ↔ k ≤ i ∧ a.cell k ≠ none := by
  rw [part_cell]; split <;> simp_all

theorem part_some {k : ℤ} {z : Site} (h : a.cell k = some z) (l : k ≤ i) : (part a i).cell k = some ⟨z.lev,z.right⟩ := by
  simp [part_cell,h,l]

theorem part_val {k : ℤ} {z : Cell} (h : (part a i).cell k = some z) :
    k ≤ i ∧ ∃ w, a.cell k = some w ∧ z = ⟨w.lev,w.right⟩ := by
  rw [part_cell] at h
  split at h
  · rename_i l
    obtain ⟨w,p,q⟩ := Option.map_eq_some_iff.mp h
    exact ⟨l,w,p,q.symm⟩
  · cases h

theorem part_update {k : ℤ} {v : Site} (e : c.cell = Function.update a.cell k (some v)) (l : k ≤ i) :
    (part c i).cell = Function.update (part a i).cell k (some ⟨v.lev,v.right⟩) := by
  funext m
  by_cases h : m = k
  · subst h; simp [part_cell,e,l]
  · rw [Function.update_of_ne h,part_cell,part_cell,e,Function.update_of_ne h]

theorem part_beyond {k : ℤ} {v : Option Site} (e : c.cell = Function.update a.cell k v) (l : i < k) :
    (part c i).cell = (part a i).cell := by
  funext m
  rw [part_cell,part_cell,e]
  by_cases h : m ≤ i
  · rw [Function.update_of_ne (by omega)]
  · simp [h]

theorem part_links (e : c.link = a.link) : (part c i).link = (part a i).link := by
  funext k; exact propext (by rw [part_link,part_link,e])
theorem part_gaves (e : c.gave = a.gave) : (part c i).gave = (part a i).gave := by
  funext k; exact propext (by rw [part_gave,part_gave,e])

/-- The break j after the event comes from the break i before it. -/
structure Pick (Q : ℤ) (a c : Field) (i j : ℤ) : Prop where
  low : 0 ≤ i
  high : i < Q-1
  low' : 0 ≤ j
  high' : j < Q-1
  before : ¬a.link i
  after : ¬c.link j
  way : i = j ∨ (a.link j ∧ c.cell j = none ∧ a.cell j ≠ none ∧ i = j-1) ∨
    (a.link j ∧ c.cell (j+1) = none ∧ a.cell (j+1) ≠ none ∧ i = j+1)

theorem Pick.flip (h : Pick Q a c i j) : Pick Q (a.flip Q) (c.flip Q) (Q-2-i) (Q-2-j) := by
  have r (i : ℤ) : Q-2-(Q-2-i) = i := by ring
  have r1 (i : ℤ) : Q-1-(Q-2-i) = i+1 := by ring
  have r2 (i : ℤ) : Q-1-(Q-2-i+1) = i := by ring
  refine ⟨by have := h.high; omega,by have := h.low; omega,by have := h.high'; omega,by have := h.low'; omega,
    by simpa only [Field.flip,r] using h.before,by simpa only [Field.flip,r] using h.after,?_⟩
  rcases h.way with e|⟨p,q,w,e⟩|⟨p,q,w,e⟩
  · exact .inl (by rw [e])
  · refine .inr (.inr ⟨by simpa only [Field.flip,r] using p,?_,?_,by omega⟩)
    · simp [Field.flip,r2,q]
    · simpa [Field.flip,r2] using w
  · refine .inr (.inl ⟨by simpa only [Field.flip,r] using p,?_,?_,by omega⟩)
    · simp [Field.flip,r1,q]
    · simpa [Field.flip,r1] using w

theorem Act.pick (st : Act Q a c hr hl) (left : ∀ i, a.link i → a.cell i ≠ none) (right : ∀ i, a.link i → a.cell (i+1) ≠ none)
    (j0 : 0 ≤ j) (jQ : j < Q-1) (br : ¬c.link j) : ∃ i, Pick Q a c i j := by
  by_cases old : a.link j
  swap
  · exact ⟨j,j0,jQ,j0,jQ,old,br,.inl rfl⟩
  cases st with
  | idle _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | markRight _ _ _ _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | markLeft _ _ _ _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | clearRight _ _ _ _ _ _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | clearLeft _ _ _ _ _ _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | release _ _ _ _ _ _ _ _ _ _ _ l _ _ => exact absurd (by rwa [l]) br
  | give i z _ _ on _ _ _ rear free _ new l _ _ _ =>
    by_cases p : j = i
    · exact absurd (p ▸ new) br
    by_cases q : j = i+1
    · exact absurd free (q ▸ left _ old)
    exact absurd ((l j p q).mpr old) br
  | back i z _ _ on _ _ _ rear free _ new l _ _ _ =>
    by_cases p : j = i-1
    · exact absurd (p ▸ new) br
    by_cases q : j = i-2
    · exact absurd free (by have := right _ old; rwa [q,show i-2+1 = i-1 by ring] at this)
    exact absurd ((l j p q).mpr old) br
  | join _ _ _ _ _ _ l _ _ => exact absurd ((l j).mpr (.inl old)) br
  | die i z _ _ on op _ _ e _ _ _ l _ _ =>
    have near : j = i ∨ j = i-1 := by by_contra q; push Not at q; exact br ((l j).mpr ⟨old,q⟩)
    rcases near with rfl|rfl
    · have q := op.resolve_left (fun q => q.2 old)
      exact ⟨j-1,by omega,by omega,j0,jQ,q.2,br,.inr (.inl ⟨old,e,by simp [on],rfl⟩)⟩
    · have q := op.resolve_right (fun q => q.2 old)
      exact ⟨i,by omega,q.1,j0,jQ,q.2,br,.inr (.inr ⟨old,by simpa using e,by simp [on],by ring⟩)⟩

/-- The contacts of the part on the left of the break. -/
def tip (hr : ℤ → Prop) (i l : ℤ) : Prop := hr l ∧ l ≤ i

theorem facing (a : Field) (Q i : ℤ) : (part (a.flip Q) (Q-2-i)).cell (Q-2-i) =
    (a.cell (i+1)).map fun z => ⟨z.lev,z.left⟩ := by
  rw [part_cell,ite_eq_left le_rfl]
  simp only [Field.flip,show Q-1-(Q-2-i) = i+1 by ring,Option.map_map]
  rfl

set_option maxHeartbeats 1000000 in
theorem Act.left (st : Act Q a c hr hl) (pk : Pick Q a c i j) :
    ∃ d, Slip Q (part a i) (part (a.flip Q) (Q-2-i)) (tip hr i) d ∧ Step d (part c j) := by
  have same (alive : ∀ k, a.cell k ≠ none → c.cell k ≠ none) : i = j := by
    rcases pk.way with e|⟨_,q,w,_⟩|⟨_,q,w,_⟩
    · exact e
    · exact absurd q (alive _ w)
    · exact absurd q (alive _ w)
  have up {k : ℤ} {v : Site} (e : c.cell = Function.update a.cell k (some v)) (m : ℤ) (h : a.cell m ≠ none) :
      c.cell m ≠ none := by
    by_cases q : m = k
    · subst q; simp [e]
    · rwa [e,Function.update_of_ne q]
  have br := pk.before
  cases st with
  | idle _ _ e l g _ =>
    obtain rfl := same fun k h => by rwa [e]
    exact ⟨_,.none rfl,.idle (by funext k; rw [part_cell,part_cell,e]) (part_links l) (part_gaves g)⟩
  | markRight k z _ _ on e l g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,?_⟩
    by_cases h : k ≤ i
    · exact .mark k _ (part_some on h) (part_update e h) (part_links l) (part_gaves g)
    · exact .idle (part_beyond e (by omega)) (part_links l) (part_gaves g)
  | markLeft k z _ _ on e l g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,.idle ?_ (part_links l) (part_gaves g)⟩
    by_cases h : k ≤ i
    · rw [part_update e h,← part_some on h,Function.update_eq_self]
    · exact part_beyond e (by omega)
  | clearRight k z _ _ on lk lo e l g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,?_⟩
    by_cases h : k ≤ i
    · have lk := lk (by have := pk.high; omega)
      have ne : k ≠ i := by rintro rfl; exact br lk
      refine .clear k _ z.lev (part_some on h) ⟨lk,by omega⟩ (fun w hw => ?_) (part_update e h) (part_links l) (part_gaves g)
      obtain ⟨_,w,p,rfl⟩ := part_val hw
      exact lo w p
    · exact .idle (part_beyond e (by omega)) (part_links l) (part_gaves g)
  | clearLeft k z _ _ on _ _ e l g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,.idle ?_ (part_links l) (part_gaves g)⟩
    by_cases h : k ≤ i
    · rw [part_update e h,← part_some on h,Function.update_eq_self]
    · exact part_beyond e (by omega)
  | release k z v _ _ on lk _ lo _ e l g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,?_⟩
    by_cases h : k ≤ i
    · have lk := lk (by have := pk.high; omega)
      have ne : k ≠ i := by rintro rfl; exact br lk
      refine .clear k _ v (part_some on h) ⟨lk,by omega⟩ (fun w hw => ?_) (part_update e h) (part_links l) (part_gaves g)
      obtain ⟨_,w,p,rfl⟩ := part_val hw
      exact lo w p
    · exact .idle (part_beyond e (by omega)) (part_links l) (part_gaves g)
  | give k z _ _ on um _ lt rear free e new l gn g _ =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,?_⟩
    have ne : i ≠ k := by rintro rfl; exact pk.after new
    by_cases h : k ≤ i
    · refine .give k _ (part_some on h) um lt ⟨rear,by omega⟩ (by simp [part_cell,free]) (part_update e (by omega))
        ⟨new,by omega⟩ ?_ ⟨gn,by omega⟩ ?_
      · intro m m1 m2; rw [part_link,part_link,l m m1 m2]
      · intro m m1; rw [part_gave,part_gave,g m m1]
    · refine .idle (part_beyond e (by omega)) ?_ ?_ <;> funext m <;> refine propext ?_
      · rw [part_link,part_link]
        by_cases w : m < i
        · rw [l m (by omega) (by omega)]
        · simp [w]
      · rw [part_gave,part_gave]
        by_cases w : m < i
        · rw [g m (by omega)]
        · simp [w]
  | back k z _ _ on um _ _ front free e new l _ _ g =>
    obtain rfl := same (up e)
    refine ⟨_,.none rfl,?_⟩
    have ne : i ≠ k-1 := by rintro rfl; exact pk.after new
    have ne' : i ≠ k := by rintro rfl; exact br front
    by_cases h : k ≤ i
    · refine .back k _ (part_some on h) um ⟨front,by omega⟩ (by simp [part_cell,free]) (part_update e (by omega))
        ⟨new,by omega⟩ ?_ (part_gaves g)
      intro m m1 m2; rw [part_link,part_link,l m m1 m2]
    · refine .idle (part_beyond e (by omega)) ?_ (part_gaves g)
      funext m; refine propext ?_
      rw [part_link,part_link]
      by_cases w : m < i
      · rw [l m (by omega) (by omega)]
      · simp [w]
  | join k _ _ here up' e l g _ =>
    obtain rfl := same fun k h => by rwa [e]
    have ne : i ≠ k := fun q => pk.after ((l i).mpr (.inr q))
    have ce : (part c i).cell = (part a i).cell := by funext m; rw [part_cell,part_cell,e]
    refine ⟨_,.none rfl,?_⟩
    by_cases h : k ≤ i
    · refine .join k (part_on.mpr ⟨h,here⟩) (part_on.mpr ⟨by omega,up'⟩) ce ?_ (part_gaves g)
      intro m; rw [part_link,part_link,l m]
      constructor
      · rintro ⟨x|x,y⟩
        · exact .inl ⟨x,y⟩
        · exact .inr x
      · rintro (⟨x,y⟩|rfl)
        · exact ⟨.inl x,y⟩
        · exact ⟨.inr rfl,by omega⟩
    · refine .idle ce ?_ (part_gaves g)
      funext m; refine propext ?_
      rw [part_link,part_link,l m]
      constructor
      · rintro ⟨x|x,y⟩
        · exact ⟨x,y⟩
        · omega
      · rintro ⟨x,y⟩; exact ⟨.inl x,y⟩
  | die k z hr' _ on op seen _ e other near near' l g _ =>
    -- Seen from the left, nothing changes at k+1.
    have over (m : ℤ) (m0 : m ≠ k) (m1 : m ≠ k-1) :
        (c.cell m).map (fun z => (⟨z.lev,z.right⟩ : Cell)) = (a.cell m).map fun z => ⟨z.lev,z.right⟩ := by
      by_cases m2 : m = k+1
      · subst m2
        rcases near' with q|⟨_,w,p,_,q⟩
        · rw [q]
        · rw [q,p]; rfl
      · rw [other m m0 m1 m2]
    have dead (m : ℤ) (h : c.cell m = none) (h' : a.cell m ≠ none) : m = k := by
      by_contra q
      by_cases m1 : m = k-1
      · subst m1
        rcases near with q|⟨_,w,_,_,q⟩
        · exact h' (q ▸ h)
        · rw [q] at h; cases h
      · have := over m q m1
        rw [h] at this
        exact h' (Option.map_eq_none_iff.mp this.symm)
    -- A lost mark at k-1.
    have slip (inside : k-1 ≤ i) : ((part c i).cell (k-1) = (part a i).cell (k-1) ∧ c.cell (k-1) = a.cell (k-1)) ∨ ∃ w : Cell,
        Soft Q (part a i) (part (a.flip Q) (Q-2-i)) (tip hr i) (k-1) ∧ (part a i).cell (k-1) = some w ∧
        (c.cell (k-1)).map (fun z => (⟨z.lev,z.right⟩ : Cell)) = some ⟨w.lev,false⟩ := by
      rcases near with q|⟨h,w,p,x,q⟩
      · exact .inl ⟨by rw [part_cell,part_cell,q],q⟩
      · have here := part_some p inside
        have shown : (c.cell (k-1)).map (fun z => (⟨z.lev,z.right⟩ : Cell)) = some ⟨w.lev,false⟩ := by rw [q]; rfl
        refine .inr ⟨⟨w.lev,w.right⟩,?_,here,shown⟩
        by_cases ki : k ≤ i
        · have there := part_some on ki
          exact ⟨⟨h,inside⟩,⟨w.lev,w.right⟩,⟨z.lev,z.right⟩,here,.inl (by rwa [show k-1+1 = k by ring]),x⟩
        · obtain rfl : i = k-1 := by omega
          have there := facing a Q (k-1)
          rw [show k-1+1 = k by ring,on] at there
          exact ⟨⟨h,inside⟩,⟨w.lev,w.right⟩,⟨z.lev,z.left⟩,here,.inr there,x⟩
    rcases pk.way with rfl|⟨lk,q,w,rfl⟩|⟨lk,q,w,rfl⟩
    · by_cases h : k ≤ i
      · -- The dying cell is in this part.
        have links (m : ℤ) : (part c i).link m ↔ (part a i).link m ∧ m ≠ k ∧ m ≠ k-1 := by
          rw [part_link,part_link,l m]
          exact ⟨fun ⟨⟨x,y,z⟩,w⟩ => ⟨⟨x,w⟩,y,z⟩,fun ⟨⟨x,w⟩,y,z⟩ => ⟨⟨x,y,z⟩,w⟩⟩
        have gaves (m : ℤ) : (part c i).gave m ↔ (part a i).gave m ∧ m ≠ k ∧ m ≠ k-1 := by
          rw [part_gave,part_gave,g m]
          exact ⟨fun ⟨⟨x,y,z⟩,w⟩ => ⟨⟨x,w⟩,y,z⟩,fun ⟨⟨x,w⟩,y,z⟩ => ⟨⟨x,y,z⟩,w⟩⟩
        have op' : ¬(part a i).link k ∨ ¬(part a i).link (k-1) := by
          rcases op with q|q
          · exact .inl fun x => q.2 x.1
          · exact .inr fun x => q.2 x.1
        have seen' : (part a i).link k → (part a i).link (k+1) → (part a i).gave (k+1) → ∀ z w,
            (part a i).cell (k+1) = some z → (part a i).cell (k+2) = some w → 0 < z.lev → z.lev < w.lev → z.mark = true := by
          rintro ⟨x,_⟩ ⟨y,_⟩ ⟨w,_⟩ z v hz hv
          obtain ⟨_,z,p,rfl⟩ := part_val hz
          obtain ⟨_,v,p',rfl⟩ := part_val hv
          exact seen x y w z v p p'
        rcases slip (by omega) with ⟨q,_⟩|⟨w,soft,p,q⟩
        · refine ⟨_,.none rfl,.die k (part_on.mpr ⟨h,by simp [on]⟩) op' seen' ?_ links gaves⟩
          funext m
          by_cases m0 : m = k
          · subst m0; simp [part_cell,e]
          rw [Function.update_of_ne m0]
          by_cases m1 : m = k-1
          · rw [m1,q]
          · rw [part_cell,part_cell,over m m0 m1]
        · refine ⟨_,.at (k-1) w soft p rfl,.die k ?_ op' ?_ ?_ links gaves⟩
          · simp only [unmark]; rw [Function.update_of_ne (by omega)]; exact part_on.mpr ⟨h,by simp [on]⟩
          · intro x y v z' w' hz hw
            simp only [unmark] at hz hw
            rw [Function.update_of_ne (by omega)] at hz hw
            exact seen' x y v z' w' hz hw
          · funext m
            by_cases m0 : m = k
            · subst m0; simp [part_cell,e]
            rw [Function.update_of_ne m0]
            by_cases m1 : m = k-1
            · subst m1; simp [unmark,part_cell,show k-1 ≤ i by omega,q]
            · simp only [unmark]; rw [Function.update_of_ne m1,part_cell,part_cell,over m m0 m1]
      · -- It lies beyond the break.
        have links : (part c i).link = (part a i).link := by
          funext m; refine propext ?_
          rw [part_link,part_link,l m]
          constructor
          · rintro ⟨⟨x,_,_⟩,y⟩; exact ⟨x,y⟩
          · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,y⟩
        have gaves : (part c i).gave = (part a i).gave := by
          funext m; refine propext ?_
          rw [part_gave,part_gave,g m]
          constructor
          · rintro ⟨⟨x,_,_⟩,y⟩; exact ⟨x,y⟩
          · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,y⟩
        have rest (m : ℤ) (m1 : m ≠ k-1 ∨ i < k-1) : (part c i).cell m = (part a i).cell m := by
          rw [part_cell,part_cell]
          by_cases mi : m ≤ i
          · rw [over m (by omega) (by omega)]
          · simp [mi]
        by_cases tip' : k-1 ≤ i
        · rcases slip tip' with ⟨q,_⟩|⟨w,soft,p,q⟩
          · refine ⟨_,.none rfl,.idle ?_ links gaves⟩
            funext m
            by_cases m1 : m = k-1
            · rw [m1,q]
            · exact rest m (.inl m1)
          · refine ⟨_,.at (k-1) w soft p rfl,.idle ?_ links gaves⟩
            funext m
            by_cases m1 : m = k-1
            · subst m1; simp [unmark,part_cell,tip',q]
            · simp only [unmark]; rw [Function.update_of_ne m1]; exact rest m (.inl m1)
        · exact ⟨_,.none rfl,.idle (funext fun m => rest m (.inr (by omega))) links gaves⟩
    · -- The break moves to the other side of the dying cell j.
      obtain rfl := dead j q w
      have links : (part c j).link = (part a (j-1)).link := by
        funext m; refine propext ?_
        rw [part_link,part_link,l m]
        constructor
        · rintro ⟨⟨x,_,_⟩,y⟩; exact ⟨x,by omega⟩
        · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,by omega⟩
      have gaves : (part c j).gave = (part a (j-1)).gave := by
        funext m; refine propext ?_
        rw [part_gave,part_gave,g m]
        constructor
        · rintro ⟨⟨x,_,_⟩,y⟩; exact ⟨x,by omega⟩
        · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,by omega⟩
      have rest (m : ℤ) (m1 : m ≠ j-1) : (part c j).cell m = (part a (j-1)).cell m := by
        rw [part_cell,part_cell]
        by_cases m0 : m = j
        · subst m0; simp [e]
        by_cases mi : m ≤ j
        · rw [ite_eq_left mi,ite_eq_left (by omega),over m m0 m1]
        · rw [ite_eq_right mi,ite_eq_right (by omega)]
      rcases slip le_rfl with ⟨_,q⟩|⟨w,soft,p,q⟩
      · refine ⟨_,.none rfl,.idle ?_ links gaves⟩
        funext m
        by_cases m1 : m = j-1
        · subst m1; rw [part_cell,part_cell,q]; simp
        · exact rest m m1
      · refine ⟨_,.at (j-1) w soft p rfl,.idle ?_ links gaves⟩
        funext m
        by_cases m1 : m = j-1
        · subst m1; simp [unmark,part_cell,q]
        · simp only [unmark]; rw [Function.update_of_ne m1]; exact rest m m1
    · obtain rfl := dead (j+1) q w
      have keep : c.cell j = a.cell j := by
        rcases near with q|⟨h,_⟩
        · simpa using q
        · exact absurd (by simpa using lk) (hr' _ h).2.2
      refine ⟨_,.none rfl,.die (j+1) (part_on.mpr ⟨le_rfl,w⟩) (.inl fun x => absurd x.2 (by omega))
        (fun x => absurd x.2 (by omega)) ?_ ?_ ?_⟩
      · funext m
        by_cases m0 : m = j+1
        · subst m0; simp [part_cell]
        rw [Function.update_of_ne m0,part_cell,part_cell]
        by_cases mi : m ≤ j
        · rw [ite_eq_left mi,ite_eq_left (by omega)]
          by_cases m1 : m = j
          · rw [m1,keep]
          · rw [over m m0 (by omega)]
        · rw [ite_eq_right mi,ite_eq_right (by omega)]
      · intro m; rw [part_link,part_link,l m]
        constructor
        · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨⟨x,by omega⟩,y,z⟩
        · rintro ⟨⟨x,w⟩,y,z⟩; exact ⟨⟨x,y,z⟩,by omega⟩
      · intro m; rw [part_gave,part_gave,g m]
        constructor
        · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨⟨x,by omega⟩,y,z⟩
        · rintro ⟨⟨x,w⟩,y,z⟩; exact ⟨⟨x,y,z⟩,by omega⟩

/-- A contact on the left is with a partner in the same part, or with the facing cell, which dies. -/
theorem Act.meet (st : Act Q a c hr hl) (pk : Pick Q a c i j) {m : ℤ} (h : tip hr i m) :
    (part a i).cell m ≠ none ∧ ¬(part a i).link m ∧ ((part a i).cell (m+1) ≠ none ∨
      ((part (a.flip Q) (Q-2-i)).cell (Q-2-m) ≠ none ∧ (part (c.flip Q) (Q-2-j)).cell (Q-2-m) = none)) := by
  obtain ⟨h,mi⟩ := h
  cases st with
  | die k z r _ on _ _ _ e _ _ _ _ _ _ =>
    obtain ⟨mk,p,q⟩ := r m h
    refine ⟨part_on.mpr ⟨mi,p⟩,fun x => q x.1,?_⟩
    have dies : m+1 = k := by omega
    rcases mi.lt_or_eq with l|rfl
    · exact .inl (part_on.mpr ⟨by omega,by simp [dies,on]⟩)
    · refine .inr ⟨by rw [facing,dies,on]; simp,?_⟩
      rw [part_cell]
      simp [Field.flip,show Q-1-(Q-2-m) = m+1 by ring,dies,e]
  | _ => exact absurd h (by first | (rename_i r _ _ _ _ _; exact r m) | simp_all)

end
end Gacs.Paper.SteadyBirth.Erosion
