module

public import Gacs.Paper.S19.Scheme

/-! Decoding commutes with sliding the line. No rule reads an absolute position,
so a history that repeats every N cells is decoded, at every level, to histories
that repeat every N cells. This is what makes "around the ring" a finite count. -/

@[expose] public section

namespace Gacs.Paper.RingShift

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

def slide {S : Type} (k : ℤ) (h : History ℤ S) : History ℤ S := fun x t => h (x+k) t
def move (k : ℤ) (D : Ten.Marks) : Ten.Marks := {p | (p.1+k,p.2) ∈ D}
def carry {q : ℕ} (k : ℤ) (w : Seven.Paths q) : Seven.Paths q := fun n x => w n (x+k)

section Damage
variable (k : ℤ) (s t : Ten.Size) (D A : Ten.Marks)

theorem move_back : move (-k) (move k A) = A := by
  ext p; simp [move]
theorem move_forth : move k (move (-k) A) = A := by
  ext p; simp [move]

theorem island_move (h : Ten.Island s t D A) : Ten.Island s t (move k D) (move k A) := by
  obtain ⟨sub,⟨⟨c,enc⟩,short⟩,far⟩ := h
  refine ⟨fun p a => sub a,⟨⟨(c.1-k,c.2),fun p a => ?_⟩,fun p a q b => ?_⟩,?_⟩
  · have := enc a
    simp only [Ten.scaled,Set.mem_ofPred_eq,Restore.slab] at this ⊢
    exact ⟨by omega,this.2⟩
  · have := short _ a _ b
    simp only [Restore.near] at this ⊢
    omega
  · rw [Ten.far_iff] at far ⊢
    intro p a q d l
    refine far _ a _ d ⟨?_,l.2⟩
    have := l.1
    simp only [Restore.near] at this ⊢
    omega

theorem island_iff : Ten.Island s t (move k D) (move k A) ↔ Ten.Island s t D A :=
  ⟨fun h => by simpa only [move_back] using island_move (-k) s t _ _ h,island_move k s t D A⟩

theorem boot_move : Ten.boot s t (move k D) = move k (Ten.boot s t D) := by
  ext p
  simp only [Ten.boot,move,Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h A i b a => ?_,fun h A i b a => ?_⟩
  · exact h (move k A) (island_move k s t D A i) (fun q m => b (q.1+k,q.2) m) a
  · have i' := (island_iff k s t D (move (-k) A)).mp (by rwa [move_forth])
    refine h (move (-k) A) i' (fun q m => b (q.1+-k,q.2) m) ?_
    simpa [move] using a

theorem damage_slide {S : Type} (bad : Set S) (h : History ℤ S) :
    Ten.damage bad (slide k h) = move k (Ten.damage bad h) := by
  ext p
  constructor
  · rintro ⟨x,t,rfl,b⟩; exact ⟨x+k,t,rfl,b⟩
  · rintro ⟨x,t,e,b⟩
    refine ⟨x-k,t,?_,by simpa [slide] using b⟩
    have a := congrArg Prod.fst e
    have c := congrArg Prod.snd e
    simp only [Ten.point] at a c
    exact Prod.ext (by simp only [Ten.point]; omega) c
end Damage

section Bottom
variable {q : ℕ} (Tr : Seven.MarkedRule q) (k : ℤ) (w : Seven.Paths (q+1))

theorem mark_carry : Ten.mark Tr (carry k w) = slide k (Ten.mark Tr w) := by
  funext x t
  simp only [Ten.mark,hold,slide]
  cases ⌊t⌋₊ with
  | zero => rfl
  | succ n =>
    have e : Strong.localRow Strong.line (carry k w) n x = Strong.localRow Strong.line w n (x+k) := by
      simp only [Strong.localRow,Strong.line,carry]
      rw [show x-1+k = x+k-1 by ring,show x+1+k = x+k+1 by ring]
    simp only [Ten.rows,e]; rfl

theorem scars_carry (b : Bottom) (n : ℕ) (w : Sample b) :
    scars b n (carry k w) = move k (scars b n w) := by
  unfold scars
  induction n with
  | zero => simp only [Ten.startup,Ten.marks,mark_carry,damage_slide]
  | succ n ih => simp only [Ten.startup]; rw [ih,boot_move]
end Bottom

section Decoder
variable {s : Level} {L A : Layer} (r : Reader s L A) (k : ℤ) (h : History ℤ L.S) (x : ℤ)

theorem place_add (i : ℕ) : Nineteen.place s x i + k = Nineteen.place s (x+k) i := by unfold Nineteen.place; ring

theorem block_slide (a : Time) : Nineteen.block s L (slide k h) x a = Nineteen.block s L h (x+k) a := by
  funext i; simp only [Nineteen.block,slide,place_add]

theorem state_slide (t : Time) : stateRow r (slide k h) x t = stateRow r h (x+k) t := by
  funext i; simp only [stateRow,slide,place_add]

theorem switch_slide (y : ℤ) (v : Time) : switch (slide k h) y v ↔ switch h (y+k) v := Iff.rfl

theorem members_slide (t : Time) : members r (slide k h) x t ↔ members r h (x+k) t := by
  simp only [members,state_slide,slide,place_add]

theorem cohort_slide (t : Time) : cohort r (slide k h) x t ↔ cohort r h (x+k) t := by
  simp only [cohort,state_slide,slide,place_add]

theorem unhurt_slide (v : Time) : unhurt s L (slide k h) x v ↔ unhurt s L h (x+k) v := by
  simp only [unhurt,Ten.I,Ten.lo,Ten.hi,Set.mem_Ico,slide]
  constructor
  · intro g y e t a b
    have := g (y-k) (by omega) t a b
    rwa [sub_add_cancel] at this
  · intro g y e t a b
    exact g (y+k) (by omega) t a b

theorem candidate_slide (v : Time) : candidate r (slide k h) x v ↔ candidate r h (x+k) v := by
  simp only [candidate,unhurt_slide,cohort_slide,switch_slide,place_add]

theorem choices_slide (t : ℕ) : choices r (slide k h) x t = choices r h (x+k) t := by
  simp only [choices,candidate_slide]

theorem low_slide (v : Time) : lowRow r (slide k h) x v ↔ lowRow r h (x+k) v := by
  simp only [lowRow,state_slide]
theorem high_slide (v : Time) : highRow r (slide k h) x v ↔ highRow r h (x+k) v := by
  simp only [highRow,state_slide]

theorem captures_slide (v : Time) : captures r (slide k h) x v ↔ captures r h (x+k) v := by
  simp only [captures,settled,patient,Nineteen.anchor,vacantBefore,candidate_slide,members_slide,
    low_slide,high_slide]

theorem supported_slide (u v : Time) :
    supported r (slide k h) x u v ↔ supported r h (x+k) u v := by
  simp only [supported,linkedDates,captures_slide,candidate_slide]

theorem commits_slide (v : Time) : commits r (slide k h) x v = commits r h (x+k) v := by
  simp only [commits,supported_slide]

theorem retained_slide (v : Time) : retained r (slide k h) x v = retained r h (x+k) v := by
  simp only [retained,commits_slide,block_slide]

theorem marked_slide (t : Time) : marked s L (slide k h) x t ↔ marked s L h (x+k) t := by
  simp only [marked,bigDamage,damage_slide,boot_move]; rfl

theorem proposal_slide (t : Time) : proposal r (slide k h) x t = proposal r h (x+k) t := by
  simp only [proposal,fromRow,marked_slide,choices_slide,retained_slide]

theorem conflict_slide {S : Type} (v : Vacancy S) (d : ℕ) (a : Config ℤ S) :
    conflict v d (fun y => a (y+k)) x ↔ conflict v d a (x+k) := by
  constructor
  · rintro ⟨y,n,c,o⟩
    exact ⟨y+k,by omega,by rwa [add_sub_add_right_eq_sub],o⟩
  · rintro ⟨y,n,c,o⟩
    refine ⟨y-k,by omega,?_,by simpa using o⟩
    rwa [show y-k-x = y-(x+k) by ring]

theorem decoded_slide : decoded r (slide k h) = slide k (decoded r h) := by
  funext x t
  have e : atTime (proposal r (slide k h)) t = fun y => atTime (proposal r h) t (y+k) := by
    funext y; exact proposal_slide r k h y t
  change filterConflicts _ _ (atTime (proposal r (slide k h)) t) x = _
  rw [e]
  simp only [filterConflicts,conflict_slide]
  rfl
end Decoder

section Whole
variable {b : Bottom} (q : Scheme b) (k : ℤ) (w : Sample b)

theorem hist_carry (n : ℕ) : hist (scheme q) n (carry k w) = slide k (hist (scheme q) n w) := by
  induction n with
  | zero => exact mark_carry b.tr k w
  | succ n ih =>
    rw [next_history,next_history,ih]
    exact decoded_slide (q.read n) k (hist (scheme q) n w)

theorem see_carry (n : ℕ) (x : ℤ) (t : Time) :
    see (shown (scheme q)) n (carry k w) x t = see (shown (scheme q)) n w (x+k) t := by
  cases n with
  | zero => simp only [see,mark_carry]; rfl
  | succ n =>
    change (layer (scheme q) (n+1)).paint (hist (scheme q) (n+1) (carry k w) x t) = _
    rw [hist_carry]; rfl

variable {q w} {N : ℤ}

/-- A path that repeats every N cells has repeating displays at all levels. -/
theorem see_repeats (p : carry N w = w) (n : ℕ) (x : ℤ) (t : Time) :
    see (shown (scheme q)) n w (x+N) t = see (shown (scheme q)) n w x t := by
  rw [← see_carry,p]

theorem scars_repeat (p : carry N w = w) (n : ℕ) (x : ℤ) (t : Time) :
    Ten.point (x+N) t ∈ scars b n w ↔ Ten.point x t ∈ scars b n w := by
  conv_rhs => rw [← p,scars_carry]
  rfl

theorem germ_repeats (p : carry N w = w) (s : Strong.Word 1) (n : ℕ) (t : Time) (x : ℤ) :
    germBlue (shown (scheme q)) w s n t (x+N) ↔ germBlue (shown (scheme q)) w s n t x := by
  have one (M : ℤ) (p : carry M w = w) (x : ℤ) (g : germBlue (shown (scheme q)) w s n t x) :
      germBlue (shown (scheme q)) w s n t (x+M) := by
    have back (y : ℤ) (r : Time) : see (shown (scheme q)) n w (y-M) r = see (shown (scheme q)) n w y r := by
      have := see_repeats (q := q) p n (y-M) r
      rw [sub_add_cancel] at this
      exact this.symm
    obtain ⟨⟨⟨y,d,a,e⟩,⟨y',r,d',a',i,e'⟩,all⟩,none⟩ := g
    refine ⟨⟨⟨y+M,d,by rwa [add_sub_add_right_eq_sub],by rwa [see_repeats p]⟩,
      ⟨y'+M,r,d',by unfold SelfOrg.across at *; rwa [add_sub_add_right_eq_sub],i,by rwa [see_repeats p]⟩,?_⟩,?_⟩
    · intro z r d c i e
      refine all (z-M) r d ?_ i (by rwa [back])
      unfold SelfOrg.across at *; rwa [show z-M-x = z-(x+M) by ring]
    · intro z d c e
      refine none (z-M) d ?_ (by rwa [back])
      unfold SelfOrg.across at *; rwa [show z-M-x = z-(x+M) by ring]
  refine ⟨fun g => ?_,one N p x⟩
  have back : carry (-N) w = w := by
    conv_lhs => rw [← p]
    funext n x; simp [carry]
  have := one (-N) back _ g
  rwa [add_neg_cancel_right] at this
end Whole

end
end Gacs.Paper.RingShift
#print axioms Gacs.Paper.RingShift.germ_repeats
#print axioms Gacs.Paper.RingShift.scars_repeat
