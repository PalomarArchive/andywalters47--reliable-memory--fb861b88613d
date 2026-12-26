module

public import Cont.Endroot
public import Cont.Struck3
public import Cont.Youngrow
public import Harbor23.WingLine

/-! **An arm does not stay at U-2.** Under the rule for the turn (`armTurn`) an arm cell may keep the age U-2 for long: until the cell
outside it lets it pass and the one inside it is at the last age. So a proof which looks one burning time back from a cell at the last
age finds perhaps a cell at U-2 and not a younger one. Here: some cell of the same arm with the same letter, a member or a cell of age
U-3, stood at most 700·Q·H before. For else all cells of the arm with this letter were at U-2 or later all the time. Then the wave of
the turn passes from the outside in, the innermost cell goes, and the others follow it from the inside out. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x y o : ℤ} {a N n m : ℕ} {t : Time} {D dye : Bool}

/-- **An arm cell which is not at the end of its colony has an inner sibling**, at any age. -/
theorem Site.inner_late (S : Site j x a N) (mn : m+266*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i))
    (off : ∀ i, m ≤ i → i ≤ n → ¬endCell (!D) (atCell j.A ⟨x,date a i⟩).toHead) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ siblings (atCell j.A ⟨x,date a i⟩) (atCell j.A ⟨Gap15.near j.A x (!D),date a i⟩) (!D) := by
  have alls : ∀ i, m ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i x y)
  obtain ⟨t,lo,hi,no⟩ := (actualPurge j).interrupt (S.checks nN alls) (by
    change date a m+266*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+266*highN j.s ≤ a+n))
  obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) lo hi
  refine ⟨i,mi,iN,?_⟩
  have on := alls i mi iN
  have st : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,date a i⟩ := by unfold atCell; rw [s]
  have st' : atCell j.A ⟨Gap15.near j.A x (!D),t⟩ = atCell j.A ⟨Gap15.near j.A x (!D),date a i⟩ := by unfold atCell; rw [s]
  have wg : (atCell j.A ⟨x,date a i⟩).kind.extension D := all i mi iN
  have bare : ¬protectedNow (neighborsAt j.A x t).center (!D) := by
    change ¬protectedNow (atCell j.A ⟨x,t⟩) (!D)
    rw [st]
    rintro (⟨h,_⟩|⟨h,_⟩|⟨_,_,h⟩|⟨h,_⟩)
    · exact on.2 h
    · rcases wg with e|e <;> rw [e] at h <;> rcases h with h|h <;> cases D <;> simp at h
    · exact off i mi iN h
    · exact wing_ng (all i mi iN) h
  have cover : supportsAt (neighborsAt j.A x t) (!D) := by
    by_contra out
    refine no ⟨!D,⟨?_,out,bare⟩,.inr (.inl ?_)⟩
    · change (atCell j.A ⟨x,t⟩).kind.live
      rw [st]; exact on.1
    · change (atCell j.A ⟨x,t⟩).kind ≠ .member
      rw [st]; exact on.2
  have kin := (Locus.contact cover).1
  change siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨Gap15.near j.A x (!D),t⟩) (!D) at kin
  rwa [st,st'] at kin

/-- The letter of a growth cell is the one it had before. -/
theorem Site.same_letter (S : Site j x a N) (nN : n+1 ≤ N) (old : wing j x D (date a n)) (g : (j.data x (date a (n+1))).kind = .growth D) :
    (j.data x (date a n)).core.val.color = (j.data x (date a (n+1))).core.val.color := by
  by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
  · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
    rw [e]
  have new : wing j x D (date a (n+1)) := .inr g
  obtain ⟨u,r,same⟩ := S.follows nN st (wing_arm new).1
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
  have b := Stage.WingLine.older (d := D) (hue := (j.data x (date a (n+1))).core.val.color) f
    (by rw [←e]; exact (wing_arm old).1) ⟨rfl,.inl g⟩ (wing_arm new).2
  rw [←e] at b
  exact b.1

/-- The turn at U-2 (`strip_turn`) of a cell at pitch 1 which has no inner sibling. -/
theorem lone_turn (q1 : 1 ≤ j.s.Q) (big : 4 ≤ j.s.U) (m1 : 1 ≤ m) (on : onAt j o D a m n) (at2 : ageAt j o D a m n+2 = j.s.U)
    (out : outIn j o D a m n)
    (inn : onAt j o D a (m-1) n → j.s.U ≤ ageAt j o D a (m-1) n+1 ∨ ageAt j o D a (m-1) n+3 < j.s.U)
    (root : m = 1 → ¬siblings (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩) (atCell j.A ⟨spot j o D ((m-1:ℕ):ℤ),date a n⟩) (!D)) : looseIn j o D a m n := by
  have own : (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val+2 = j.s.U := at2
  refine ⟨?_,.inl fun dir => ?_⟩
  · rintro ⟨_,⟨_,h⟩|⟨_,h⟩⟩
    · exact h (strip_ready on out)
    · refine h fun E g adj k ad at2' => ?_
      have g' : (j.data (spot j o D (m:ℤ)) (date a n)).kind = .growth E := g
      obtain rfl : E = D := by
        rcases on.1 with e|e
        · rw [e] at g'; exact Kind.noConfusion g'
        · rw [e] at g'; exact (Kind.growth.inj g').symm
      have nb := (Stage.nearby (j := j) (x := spot j o E (m:ℤ)) (t := date a n) (i := !E) adj).2
      change ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side (!E)).2 =
        j.data (Gap15.near j.A (spot j o E (m:ℤ)) (!E)) (date a n) at nb
      rw [spot_in m1] at nb
      have k' : (j.data (spot j o E ((m-1:ℕ):ℤ)) (date a n)).kind = .growth E := by rw [←nb]; exact k
      have ad' : ((j.data (spot j o E ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) =
          (j.data (spot j o E (m:ℤ)) (date a n)).repair.addr.val+sign (!E) := by rw [←nb]; exact ad
      have ages : ageAt j o E a (m-1) n = j.s.U-2 := by
        have h2 : ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side (!E)).2.repair.age.val = j.s.U-2 := at2'
        rw [nb] at h2; exact h2
      have there : onAt j o E a (m-1) n := by
        refine ⟨.inr k',?_⟩
        rw [ad',away_in,on.2]
        omega
      have := inn there
      omega
  · have low : ageAt j o D a m n+1 < j.s.U := by omega
    have c0 : (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val ≠ 0 := by omega
    by_cases hd : dir = D
    · subst hd
      unfold looseAt
      rw [spot_out]
      intro sib
      have lay := ages_near sib (Nat.pos_of_ne_zero c0) low
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun z => absurd z c0)
        (fun _ yw (aw : away j.s dir (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.addr.val = _) => ?_)
        (fun h => absurd h (by cases dir <;> simp))
      have l1 := lay.1
      change (j.data (spot j o dir (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.age.val+1 at l1
      have o1 := out ⟨yw,by have := on.2; rw [aw,this]; push_cast; rfl⟩
      unfold ageAt ageOf at o1
      change (j.data (spot j o dir (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.age.val
      omega
    · have hd' : dir = !D := by cases dir <;> cases D <;> simp at hd ⊢
      subst hd'
      unfold looseAt
      rw [spot_in m1]
      intro sib
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun z => absurd z c0)
        (fun h => absurd h (by cases D <;> simp))
        (fun _ yk (aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val =
          away j.s D (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val-1) lay => ?_)
      change (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.age.val at lay
      rcases yk with yw|ym
      · have o1 := inn ⟨yw,by have := on.2; omega⟩
        unfold ageAt ageOf at o1
        omega
      · have z : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val = 0 := by
          rw [ym.2]; exact away_end j.s D
        have := on.2
        obtain rfl : m = 1 := by omega
        exact (root rfl sib).elim

/-- A cell of the arm with the letter dye, at U-2 or later. -/
def lateIn (j : Stage p d) (o : ℤ) (D dye : Bool) (a m n : ℕ) : Prop :=
  onAt j o D a m n ∧ growIn j o D a m n ∧ (j.data (spot j o D (m:ℤ)) (date a n)).core.val.color = dye ∧ j.s.U ≤ ageAt j o D a m n+2

/-- No member and no younger cell with the letter dye stands in the strip. -/
def aged (j : Stage p d) (o : ℤ) (D dye : Bool) (a N : ℕ) : Prop :=
  ∀ m i, m ≤ j.s.Q → i ≤ N → Stage.WingLine.badge D dye (headAt j.r j.h ⟨spot j o D (m:ℤ),date a i⟩) →
    away j.s D (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val = (m:ℤ) → j.s.U ≤ ageAt j o D a m i+3 →
    growIn j o D a m i ∧ j.s.U ≤ ageAt j o D a m i+2

section
variable (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (old : aged j o D dye a N)
include sites old

/-- Such a cell stood all along. -/
theorem late_stands (nN : n ≤ N) (h : lateIn j o D dye a m n) : ∀ i, i ≤ n → lateIn j o D dye a m i := by
  have mQ : m ≤ j.s.Q := by have := (wing_far h.1.1).2; have := h.1.2; omega
  have S := sites m (by omega)
  induction n with
  | zero => intro i i0; rwa [show i = 0 by omega]
  | succ n ih =>
    intro i iN
    rcases Nat.lt_or_ge n i with l|l
    · rwa [show i = n+1 by omega]
    refine ih (by omega) ?_ i l
    have w : wing j (spot j o D (m:ℤ)) D (date a n) := by
      by_contra no
      have y := S.green nN (fun q => no (S.wing_back nN h.1.1 q.1)) (wing_arm h.1.1)
      have := h.2.2.2
      unfold ageAt at this
      omega
    have k := S.kind_keep (m := n) (n := n+1) (by omega) nN fun i x y => by
      rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
      exacts [w,h.1.1]
    have e := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => by
      rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
      exacts [wing_arm w,wing_arm h.1.1]).1
    have g : growIn j o D a m n := by have := h.2.1; unfold growIn at this ⊢; rw [←k]; exact this
    have aw : away j.s D (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val = (m:ℤ) := by
      have e' : (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val =
        (j.data (spot j o D (m:ℤ)) (date a (n+1))).repair.addr.val := e
      rw [e']; exact h.1.2
    have hue := (S.same_letter nN w h.2.1).trans h.2.2.1
    have up := S.single nN (wing_arm w) (wing_arm h.1.1)
    have top := h.2.2.2
    have r := old m n mQ (by omega) ⟨hue,.inl g⟩ aw (by unfold ageAt at top ⊢; omega)
    exact ⟨⟨w,aw⟩,g,hue,r.2⟩

/-- Up to a burning time before a date at which it stands its age is U-2. -/
theorem late_two (nN : n ≤ N) (h : lateIn j o D dye a m n) (i : ℕ) (iN : i+267*highN j.s ≤ n) : ageAt j o D a m i+2 = j.s.U := by
  have mQ : m ≤ j.s.Q := by have := (wing_far h.1.1).2; have := h.1.2; omega
  have S := sites m (by omega)
  have all := late_stands sites old nN h
  have b := burnt S iN nN fun q _ y => wing_arm (all q y).1.1
  have c := (all i (by omega)).2.2.2
  have l : ageAt j o D a m i < j.s.U := (j.data _ _).repair.age.isLt
  unfold ageAt at *
  omega

omit sites in
/-- The inner sibling of such a cell is one, too. -/
theorem late_inner (U4 : 4 ≤ j.s.U) (m1 : 1 ≤ m) (h : lateIn j o D dye a m n) (nN : n ≤ N) (at2 : ageAt j o D a m n+2 = j.s.U)
    (sib : siblings (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩) (atCell j.A ⟨spot j o D ((m-1:ℕ):ℤ),date a n⟩) (!D)) :
    lateIn j o D dye a (m-1) n := by
  have mQ : m ≤ j.s.Q := by have := (wing_far h.1.1).2; have := h.1.2; omega
  have a2 : (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩).age.val+2 = j.s.U := at2
  have pos : 0 < (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩).age.val := by omega
  have low : (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩).age.val+1 < j.s.U := by omega
  have lay := layer_of sib pos low
  have work := sib.2.2.1.resolve_right fun cut => by
    rcases cut.crossing with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l
    · exact pos.ne' l.1
    · have l1 : (atCell j.A ⟨spot j o D (m:ℤ),date a n⟩).age.val = j.s.U-1 := l.2
      omega
  have b : Stage.WingLine.badge D dye (headAt j.r j.h ⟨spot j o D ((m-1:ℕ):ℤ),date a n⟩) :=
    Stage.WingLine.touch (Stage.WingLine.tied j) (!D) sib work (wing_arm h.1.1).2 ⟨h.2.2.1,.inl h.2.1⟩
  have ad : (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val =
      (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val+sign (!D) := work.2.1
  have aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val = ((m-1:ℕ):ℤ) := by
    rw [ad,away_in,h.1.2]; omega
  have ag : j.s.U ≤ ageAt j o D a (m-1) n+3 := by
    change _ ≤ (atCell j.A ⟨spot j o D ((m-1:ℕ):ℤ),date a n⟩).age.val+3
    omega
  have r := old (m-1) n (by omega) nN b aw ag
  exact ⟨⟨.inr r.1,aw⟩,r.1,b.1,r.2⟩

omit old in
/-- A run of a standing cell. -/
theorem on_run {i : ℕ} (iN : i ≤ N) (on : onAt j o D a m i) :
    ∃ f, f ≤ i ∧ (∀ q, f ≤ q → q ≤ i → onAt j o D a m q) ∧ (f = 0 ∨ ¬wing j (spot j o D (m:ℤ)) D (date a (f-1))) := by
  have mQ : m ≤ j.s.Q := by have := (wing_far on.1).2; have := on.2; omega
  have S := sites m (by omega)
  obtain ⟨f,fi,all,st⟩ := run_start (P := fun i => wing j (spot j o D (m:ℤ)) D (date a i)) on.1
  refine ⟨f,fi,fun q x y => ⟨all q x y,?_⟩,st⟩
  have e : (j.data (spot j o D (m:ℤ)) (date a q)).repair.addr.val =
    (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val := (S.keeps y iN fun q u v => wing_arm (all q (by omega) v)).1
  rw [e]; exact on.2

/-- An arm cell near the same age, soon after such a cell at its pitch, is that cell. -/
theorem late_carry (cut : stopAt j.s+10000 ≤ j.s.U) {q i : ℕ} (h : lateIn j o D dye a m q) (qi : q ≤ i) (short : i ≤ q+266*highN j.s)
    (iN : i ≤ N) (on : onAt j o D a m i) (near : j.s.U ≤ ageAt j o D a m i+3) : lateIn j o D dye a m i := by
  have mQ : m ≤ j.s.Q := by have := (wing_far on.1).2; have := on.2; omega
  have S := sites m (by omega)
  obtain ⟨f,fi,held,st⟩ := on_run sites iN on
  have fq : f ≤ q := by
    by_contra late
    have f1 : 1 ≤ f := by omega
    have off := st.resolve_left (by omega)
    have y := (strip sites).young m (f-1) (by omega) (fun z => off z.1) (by rw [Nat.sub_add_cancel f1]; exact held f le_rfl fi)
    have y' := S.young (n := f-1) (by omega) (fun z => off (S.wing_back (by omega) (by rw [Nat.sub_add_cancel f1]; exact (held f le_rfl fi).1) z.1))
      (by rw [Nat.sub_add_cancel f1]; exact wing_arm (held f le_rfl fi).1)
    rw [Nat.sub_add_cancel f1] at y'
    have sp := S.speed fi iN fun q u v => wing_arm (held q u v).1
    have t1 := tread_low (j.data (spot j o D (m:ℤ)) (date a i))
    have t2 := tread_high (j.data (spot j o D (m:ℤ)) (date a f))
    have r := ratio j.s
    have lp := low_pos j.s
    unfold ageAt ageOf at near
    unfold ageOf at y'
    have a1 := Nat.mul_le_mul_left (lowN j.s) (show tread (j.data (spot j o D (m:ℤ)) (date a f))+1+400 ≤
      tread (j.data (spot j o D (m:ℤ)) (date a i)) by omega)
    rw [Nat.mul_add] at a1
    omega
  have carry : ∀ r, q ≤ r → r ≤ i → growIn j o D a m r ∧ (j.data (spot j o D (m:ℤ)) (date a r)).core.val.color = dye := by
    intro r qr
    induction r, qr using Nat.le_induction with
    | base => exact fun _ => ⟨h.2.1,h.2.2.1⟩
    | succ r qr ih =>
      intro ri
      obtain ⟨_,c⟩ := ih (by omega)
      have g : growIn j o D a m (r+1) :=
        (S.kind_keep (m := q) (n := r+1) (by omega) (by omega) fun q' u v => (held q' (by omega) (by omega)).1).trans h.2.1
      exact ⟨g,(S.same_letter (by omega) (held r (by omega) (by omega)).1 g).symm.trans c⟩
  obtain ⟨g,c⟩ := carry i qi le_rfl
  exact ⟨on,g,c,(old m i mQ iN ⟨c,.inl g⟩ on.2 near).2⟩

/-- From pitch 2 on the inner side of an arm cell is not the end of its colony. -/
theorem no_end {i : ℕ} (on : onAt j o D a (m+1) i) (m1 : 1 ≤ m) : ¬endCell (!D) (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a i⟩).toHead := by
  have mQ : m+1 ≤ j.s.Q := by have := (wing_far on.1).2; have := on.2; omega
  have aw' : away j.s D (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a i⟩).addr.val = ((m+1:ℕ):ℤ) := on.2
  intro e
  unfold endCell Twelve.index endAddr at e
  unfold away at aw'
  cases D
  · simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true] at aw' e
    change ((atCell j.A ⟨spot j o false ((m+1:ℕ):ℤ),date a i⟩).addr.val:ℤ) % (j.s.Q:ℤ) = (j.s.Q:ℤ)-1 at e
    rw [←Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · simp only [ite_true,Bool.not_true,Bool.false_eq_true,ite_false] at aw' e
    change ((atCell j.A ⟨spot j o true ((m+1:ℕ):ℤ),date a i⟩).addr.val:ℤ) % (j.s.Q:ℤ) = 0 at e
    rw [←Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

/-- A cell of the arm just outside such a cell, near the same age, is one, too. -/
theorem late_outer (cut : stopAt j.s+10000 ≤ j.s.U) (m1 : 1 ≤ m) {i : ℕ} (i0 : 267*highN j.s ≤ i) (iN : i ≤ N)
    (h : lateIn j o D dye a m i) (on : onAt j o D a (m+1) i) (near : j.s.U ≤ ageAt j o D a (m+1) i+3) : lateIn j o D dye a (m+1) i := by
  have mQ : m+1 ≤ j.s.Q := by have := (wing_far on.1).2; have := on.2; omega
  have S := sites (m+1) (by omega)
  have H1 : 1 ≤ highN j.s := by have := low_pos j.s; have := low_high j.s; omega
  have here := late_stands sites old iN h
  obtain ⟨f,fi,held,st⟩ := on_run sites iN on
  by_cases long : f+266*highN j.s ≤ i
  · -- it stood for long: at some date it was a sibling of the inner cell
    have ages : ∀ q, i-266*highN j.s ≤ q → q ≤ i → j.s.U ≤ ageAt j o D a (m+1) q+1000 := by
      intro q x y
      have sp := S.speed y iN fun q u v => wing_arm (held q (by omega) v).1
      have t1 := tread_low (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a i))
      have t2 := tread_high (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a q))
      have r := ratio j.s
      have lp := low_pos j.s
      unfold ageAt ageOf at near ⊢
      by_contra far
      have a1 := Nat.mul_le_mul_left (lowN j.s) (show tread (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a q))+1+400 ≤
        tread (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a i)) by omega)
      rw [Nat.mul_add] at a1
      omega
    obtain ⟨q,q1,q2,sib⟩ := S.inner_late (D := D) (m := i-266*highN j.s) (n := i) (by omega) iN (fun q x y => (held q (by omega) y).1)
      (fun q x y => no_end sites old (held q (by omega) y) m1)
    have hq := here q q2
    have onq := held q (by omega) q2
    rw [spot_in (by omega),Nat.add_sub_cancel] at sib
    have a2 : j.s.U ≤ (atCell j.A ⟨spot j o D (m:ℤ),date a q⟩).age.val+2 := hq.2.2.2
    have a1 : j.s.U ≤ (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).age.val+1000 := ages q q1 q2
    have work := sib.2.2.1.resolve_right fun cut' => by
      rcases cut'.crossing with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l
      · have l2 : (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).age.val = 0 := l.1
        omega
      · have l2 : (atCell j.A ⟨spot j o D (m:ℤ),date a q⟩).age.val = 0 := l.1
        omega
    have al : along (atCell j.A ⟨spot j o D (m:ℤ),date a q⟩).kind := by
      rw [show (atCell j.A ⟨spot j o D (m:ℤ),date a q⟩).kind = .growth D from hq.2.1]; cases D <;> simp [Thirteen.along]
    have bl : along (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).kind := by
      rcases (show (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).kind.extension D from onq.1) with e|e <;> rw [e] <;> cases D <;> simp [Thirteen.along]
    have eq := work.2.2.2.1.2 bl al
    have gq : growIn j o D a (m+1) q := eq.1.trans hq.2.1
    have cq : (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a q)).core.val.color = dye := by
      have same := sib.2.2.2.1
      exact (show (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).color = (atCell j.A ⟨spot j o D (m:ℤ),date a q⟩).color from same).trans hq.2.2.1
    have nearq : lateIn j o D dye a (m+1) q := by
      refine ⟨onq,gq,cq,?_⟩
      have lay : j.s.U ≤ (atCell j.A ⟨spot j o D ((m+1:ℕ):ℤ),date a q⟩).age.val+3 := by
        rcases work.1 with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
      exact (old (m+1) q mQ (by omega) ⟨cq,.inl gq⟩ onq.2 lay).2
    exact late_carry sites old cut nearq q2 (by omega) iN on near
  · -- it was written by the inner cell, which was too old for that
    exfalso
    have off := st.resolve_left (by omega)
    have f1 : 1 ≤ f := by omega
    have C := strip sites
    have new := held f le_rfl fi
    have b := C.born (m+1) (f-1) (by omega) (by omega) (by omega) (fun q => off q.1) (by rw [Nat.sub_add_cancel f1]; exact new)
    have y := C.young (m+1) (f-1) (by omega) (fun q => off q.1) (by rw [Nat.sub_add_cancel f1]; exact new)
    rw [Nat.sub_add_cancel f1] at b y
    rw [Nat.add_sub_cancel] at b
    obtain ⟨_,q,q1,_,_,same⟩ := b
    have := (here q (by omega)).2.2.2
    omega

/-- The arm cell just inside such a cell at U-2, near the same age, is one, too. -/
theorem late_within (U4 : 4 ≤ j.s.U) (cut : stopAt j.s+10000 ≤ j.s.U) (m1 : 1 ≤ m) {i : ℕ} (i0 : 267*highN j.s ≤ i) (iN : i ≤ N)
    (h : lateIn j o D dye a (m+1) i) (at2 : ageAt j o D a (m+1) i+2 = j.s.U) (on : onAt j o D a m i) (near : j.s.U ≤ ageAt j o D a m i+3) :
    lateIn j o D dye a m i := by
  have mQ : m+1 ≤ j.s.Q := by have := (wing_far h.1.1).2; have := h.1.2; omega
  have S := sites (m+1) (by omega)
  have here := late_stands sites old iN h
  obtain ⟨q,q1,q2,sib⟩ := S.inner_late (D := D) (m := i-266*highN j.s) (n := i) (by omega) iN (fun q _ y => (here q y).1.1)
    (fun q _ y => no_end sites old (here q y).1 m1)
  rw [spot_in (by omega)] at sib
  have up := (S.keeps q2 iN fun q _ y => wing_arm (here q y).1.1).2
  have aq := (here q q2).2.2.2
  have r := late_inner old U4 (by omega) (here q q2) (by omega) (by unfold ageAt at *; omega) sib
  exact late_carry sites old cut r q2 (by omega) iN on near

/-- **The calls of such a cell at U-2 count** when the outer and the inner cell let them. -/
theorem late_loose (U4 : 4 ≤ j.s.U) (cut : stopAt j.s+10000 ≤ j.s.U) (m1 : 1 ≤ m) {i : ℕ} (i0 : 267*highN j.s ≤ i) (iN : i ≤ N)
    (h : lateIn j o D dye a m i) (at2 : ageAt j o D a m i+2 = j.s.U)
    (out : lateIn j o D dye a (m+1) i → j.s.U ≤ ageAt j o D a (m+1) i+1 ∨ (ageAt j o D a (m+1) i+2 = j.s.U ∧ setIn j o D a (m+1) i))
    (inn : lateIn j o D dye a (m-1) i → j.s.U ≤ ageAt j o D a (m-1) i+1) : looseIn j o D a m i := by
  refine lone_turn (by have := two_le j; omega) U4 m1 h.1 at2 (fun on => ?_) (fun on => ?_) (fun e sib => ?_)
  · by_cases near : j.s.U ≤ ageAt j o D a (m+1) i+3
    · exact (out (late_outer sites old cut m1 i0 iN h on near)).imp_right .inl
    · exact .inr (.inr (by omega))
  · by_cases near : j.s.U ≤ ageAt j o D a (m-1) i+3
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
      rw [Nat.add_sub_cancel] at on near inn ⊢
      rcases Nat.eq_zero_or_pos k with rfl|k1
      · exact ((strip sites).zero i on).elim
      · exact .inl (inn (late_within sites old U4 cut k1 i0 iN h at2 on near))
    · exact .inr (by omega)
  · have r := late_inner old U4 m1 h iN at2 sib
    subst e
    exact (strip sites).zero i r.1

/-- What such a cell needs from the outer one. -/
theorem late_out (cut : stopAt j.s+10000 ≤ j.s.U) (m1 : 1 ≤ m) {i : ℕ} (i0 : 267*highN j.s ≤ i) (iN : i ≤ N) (h : lateIn j o D dye a m i)
    (out : lateIn j o D dye a (m+1) i → j.s.U ≤ ageAt j o D a (m+1) i+1 ∨ (ageAt j o D a (m+1) i+2 = j.s.U ∧ setIn j o D a (m+1) i)) :
    outIn j o D a m i := fun on => by
  by_cases near : j.s.U ≤ ageAt j o D a (m+1) i+3
  · exact (out (late_outer sites old cut m1 i0 iN h on near)).imp_right .inl
  · exact .inr (.inr (by omega))

end

/-- The cells at U-2 or later in a later window. -/
theorem lateIn_shift (r i : ℕ) : lateIn j o D dye (a+r) m i = lateIn j o D dye a m (r+i) := by
  unfold lateIn onAt growIn ageAt
  rw [date_shift]

/-- **The late cells are a climb** of their own, without a root, in the window from the date r on. -/
theorem late_climb (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (old : aged j o D dye a N) (U4 : 4 ≤ j.s.U)
    (cut : stopAt j.s+10000 ≤ j.s.U) (rN : 267*highN j.s ≤ N) :
    Climb (highN j.s) j.s.Q j.s.U (N-267*highN j.s) (lateIn j o D dye (a+267*highN j.s)) (ageAt j o D (a+267*highN j.s))
      (oweAt j o D (a+267*highN j.s)) (fun _ => False) (oldIn j o D (a+267*highN j.s)) (looseIn j o D (a+267*highN j.s)) := by
  have C := strip fun k kQ => (sites k kQ).shift rN
  have sh := fun m i => lateIn_shift (j := j) (o := o) (D := D) (dye := dye) (a := a) (m := m) (267*highN j.s) i
  have ag : ∀ m i, ageAt j o D (a+267*highN j.s) m i = ageAt j o D a m (267*highN j.s+i) := fun m i => by unfold ageAt; rw [date_shift]
  have lo : ∀ m i, looseIn j o D (a+267*highN j.s) m i = looseIn j o D a m (267*highN j.s+i) := fun m i => by unfold looseIn; rw [date_shift]
  have se : ∀ m i, setIn j o D (a+267*highN j.s) m i = setIn j o D a m (267*highN j.s+i) := fun m i => by unfold setIn growIn; rw [date_shift]
  have ot : ∀ m i, outIn j o D (a+267*highN j.s) m i = outIn j o D a m (267*highN j.s+i) := fun m i => by
    unfold outIn onAt setIn growIn ageAt; rw [date_shift]
  have back : ∀ m n, n+1 ≤ N-267*highN j.s → ¬lateIn j o D dye (a+267*highN j.s) m n → ¬lateIn j o D dye (a+267*highN j.s) m (n+1) :=
    fun m n nN off new => off (by rw [sh] at new ⊢; exact late_stands sites old (by omega) new _ (by omega))
  refine ⟨fun n h => C.zero n h.1,fun n h => C.edge n h.1,fun m b c bc cN al => C.mono m b c bc cN fun i x y => (al i x y).1,
    fun m n _ _ nN off new => (back m n nN off new).elim,fun m n l nN h => C.fresh m n l nN h.1,
    fun m b c bc cN al => C.keep m b c bc cN fun i x y => (al i x y).1,
    fun m b c hb cN al => C.ticks m b c hb cN fun i x y => (al i x y).1,
    fun m b c off bc cN al => (back m b (by omega) off (al (b+1) le_rfl bc)).elim,
    C.owes,fun m i _ _ _ h low => by have := h.2.2.2; omega,C.short,
    fun m b c bc cN al => C.burnt m b c bc cN fun i x y => (al i x y).1,fun m n h => C.cap m n h.1,
    fun m n nN off new => (back m n nN off new).elim,
    setIn j o D (a+267*highN j.s),fun m i m1 mQ _ iN h at2 out inn _ => ?_,fun m b c m1 mQ _ bc cN al => ?_⟩
  · simp only [sh,ag,se,lo] at h at2 out inn ⊢
    refine late_loose sites old U4 cut m1 (by omega) (by omega) h at2 (fun q => ?_) (fun q => ?_)
    · have := q.2.2.2
      rcases out q with o|o|o
      exacts [.inl o,.inr o,by omega]
    · have := q.2.2.2
      have := inn q
      omega
  · refine strip_rest ((sites m (by omega)).shift rN) ((sites (m-1) (by omega)).shift rN) m1 bc cN fun i x y => ?_
    obtain ⟨h1,h2,h3⟩ := al i x y
    refine ⟨⟨h1.1.1,h1.2⟩,⟨h2.1.1,h2.2⟩,?_⟩
    rw [ot]
    have h := h1.1
    rw [sh] at h
    refine late_out sites old cut m1 (by omega) (by omega) h fun q => ?_
    have := q.2.2.2
    simp only [sh,ag,se] at h3
    rcases h3 q with o|o|o
    exacts [.inl o,.inr o,by omega]

/-- **No late cell without a younger one.** -/
theorem none_late (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (old : aged j o D dye a N) (U4 : 4 ≤ j.s.U)
    (cut : stopAt j.s+10000 ≤ j.s.U) (long : 264*(j.s.Q*highN j.s)+536*highN j.s ≤ N) : ¬lateIn j o D dye a m N := by
  intro h
  have m1 : 1 ≤ m := by have := (wing_far h.1.1).1; have := h.1.2; omega
  have mQ : m ≤ j.s.Q := by have := (wing_far h.1.1).2; have := h.1.2; omega
  have two := late_two sites old le_rfl h (N-267*highN j.s) (by omega)
  have st := late_stands sites old le_rfl h (N-267*highN j.s) (by omega)
  have C := late_climb sites old U4 cut (by omega)
  have e : 267*highN j.s+(N-267*highN j.s-267*highN j.s) = N-267*highN j.s := by omega
  have mul : m*(132*highN j.s) ≤ j.s.Q*(132*highN j.s) := Nat.mul_le_mul_right _ mQ
  have e264 : j.s.Q*(132*highN j.s)+j.s.Q*(132*highN j.s) = 264*(j.s.Q*highN j.s) := by ring
  have t := C.turned (V := 2*highN j.s) le_rfl (fun _ _ _ _ _ _ h => h.2.2.2) (fun _ _ _ h => h.elim) m m1 mQ
    (N-267*highN j.s-267*highN j.s) (by omega) (by omega) (by rw [lateIn_shift,e]; exact st)
  unfold ageAt at t two
  rw [date_shift,e] at t
  omega

end
end Gacs.Paper.SteadyBirth.Ext

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {a b u v : Time} {D dye : Bool}

/-- **Before a late arm cell a calm cell of its arm stood**: a member or a cell of age U-3 with the same letter, at most 800·Q·H before. -/
theorem calm_before (fund : funded j.s) (dry : j.clearBand o a b) (early : a+9*j.s.high ≤ u) (now : resident j.r j.h o ⟨x,v⟩)
    (tag : Stage.WingLine.badge D dye (headAt j.r j.h ⟨x,v⟩)) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (late : j.s.U ≤ (headAt j.r j.h ⟨x,v⟩).age.val+2) (far : u+800*halfRead j.s ≤ v) (hi : v ≤ b) :
    ∃ y t, u ≤ t ∧ t ≤ v ∧ resident j.r j.h o ⟨y,t⟩ ∧ Stage.WingLine.badge D dye (headAt j.r j.h ⟨y,t⟩) ∧
      calm (headAt j.r j.h ⟨y,t⟩) ∧ j.s.U ≤ (headAt j.r j.h ⟨y,t⟩).age.val+3 := by
  by_contra none
  have two := two_le j
  have q210 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := by have := low_pos j.s; have := low_high j.s; omega
  have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit fund).2.2 |> fun h => by
    simpa [shrinkAges] using h
  have QH : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ q210
  set M := 264*(j.s.Q*highN j.s)+536*highN j.s with hM
  have hu : u ≤ ((⌈u⌉₊:ℕ):Time) := Nat.le_ceil u
  have hu' : ((⌈u⌉₊:ℕ):Time) < u+1 := Nat.ceil_lt_add_one zero_le
  have hr : halfRead j.s = ((j.s.Q*highN j.s:ℕ):Time) := by unfold halfRead; push_cast; rfl
  have start : date ⌈u⌉₊ M ≤ v := by
    refine le_trans ?_ far
    unfold date
    rw [Nat.cast_add,hr]
    have : 1+((M:ℕ):Time) ≤ 800*((j.s.Q*highN j.s:ℕ):Time) := by exact_mod_cast (by omega : 1+M ≤ 800*(j.s.Q*highN j.s))
    calc ((⌈u⌉₊:ℕ):Time)+(M:Time) ≤ u+1+(M:Time) := add_le_add_left hu'.le _
      _ = u+(1+(M:Time)) := by ring
      _ ≤ _ := add_le_add_right this _
  obtain ⟨N,MN,_,Nv,same⟩ := grid_of (j := j) (n := ⌈v⌉₊) start (by
    unfold date
    exact (Nat.le_ceil v).trans (by exact_mod_cast Nat.le_add_left _ _))
  have sm : ∀ y, headAt j.r j.h ⟨y,v⟩ = headAt j.r j.h ⟨y,date ⌈u⌉₊ N⟩ := fun y => by
    change atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,date ⌈u⌉₊ N⟩
    unfold atCell; rw [same]
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B := by rw [(limits j.s).1]; push_cast; ring
  have b210 : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast q210) B.le
  have base : date ⌈u⌉₊ 0 = ((⌈u⌉₊:ℕ):Time) := by unfold date; rw [Nat.add_zero]
  have from_u : ∀ q, u ≤ date ⌈u⌉₊ q := fun q => hu.trans (base.symm.le.trans (date_le.mpr (Nat.zero_le _)))
  let e : ℤ := pt j o (if D then (j.s.Q:ℤ)-1 else 0)
  have sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j e D (k:ℤ)) ⌈u⌉₊ N := fun k kQ => by
    refine ext_site (site_of_dry fund ?_ fun w m t t1 t2 => dry w ?_ t ?_ ?_)
    · have : 9*j.s.high ≤ ((⌈u⌉₊:ℕ):Time) := (le_add_self.trans early).trans hu
      have : 9*highN j.s ≤ ⌈u⌉₊ := by rw [←high_cast] at this; exact_mod_cast this
      omega
    · have k1 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)+1)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B.le
      have k0 : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
      rw [add_mul,one_mul] at k1
      rw [abs_le] at m
      unfold Stage.reach
      rw [wide]
      have pl : Ext.spot j e D (k:ℤ) = if D then o+(j.s.Q:ℤ)*j.s.B-j.s.B+(k:ℤ)*j.s.B else o-(k:ℤ)*j.s.B := by
        have s0 : sign false = -1 := rfl
        have s1 : sign true = 1 := rfl
        cases D <;> simp only [e,Ext.spot,pt,s0,s1,Bool.false_eq_true,ite_false,ite_true] <;> ring
      rw [pl] at m
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at m <;> constructor <;> omega
    · have := (early.trans (from_u 0)).trans_lt t1
      have h : a+9*j.s.high < t+9*j.s.high := this
      exact (lt_of_add_lt_add_right h).trans_le le_self_add
    · exact t2.trans (add_le_add_left (Nv.trans hi) _)
  have place : ∀ (m : ℕ) (r : ℤ), away j.s D r = (m:ℤ) → Ext.spot j e D (m:ℤ) = o+r*(j.s.B:ℤ) := fun m r h => by
    rw [←h]
    have s0 : sign false = -1 := rfl
    have s1 : sign true = 1 := rfl
    cases D <;> simp only [e,Ext.spot,pt,away,s0,s1,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have old : Ext.aged j e D dye ⌈u⌉₊ N := fun m i mQ iN tag' aw ag => by
    by_contra no
    refine none ⟨Ext.spot j e D (m:ℤ),date ⌈u⌉₊ i,from_u i,(date_le.mpr iN).trans Nv,⟨?_,?_,place m _ aw⟩,tag',?_,ag⟩
    · rcases tag'.2 with k|⟨k,_⟩ <;> rw [k] <;> constructor <;> simp
    · rcases tag'.2 with k|⟨k,_⟩ <;> rw [k] <;> simp
    · unfold calm
      by_contra nc
      rw [not_or] at nc
      refine no ⟨tag'.2.resolve_right fun k => nc.2 k.1,?_⟩
      have : ¬Ext.ageAt j e D ⌈u⌉₊ m i < j.s.U-2 := nc.1
      omega
  rw [sm] at tag out late
  have kind := tag.2.resolve_right fun k => out k.1
  have on : Ext.wing j x D (date ⌈u⌉₊ N) := .inr kind
  have fr := Ext.wing_far on
  obtain ⟨m,hm⟩ : ∃ m : ℕ, away j.s D (j.data x (date ⌈u⌉₊ N)).repair.addr.val = (m:ℤ) := ⟨(away j.s D (j.data x (date ⌈u⌉₊ N)).repair.addr.val).toNat,by omega⟩
  have xe : x = Ext.spot j e D (m:ℤ) := by
    have h := now.2.2
    rw [sm] at h
    exact h.trans (place m _ hm).symm
  subst xe
  refine Ext.none_late (m := m) sites old (by omega) (by omega) MN ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact on
  · exact hm
  · exact kind
  · exact tag.1
  · exact late

/-- The phase is kept for an earlier date and a later age. -/
theorem phase_old {s : Level} {l t : Time} {k m : ℕ} (paid : priorPhase s l v k) (tv : t ≤ v) (km : k ≤ m) : priorPhase s l t m := by
  have h : v+s.low/4 ≤ l+k*(s.low/4) := paid
  exact (add_le_add_left tv _).trans (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast km) zero_le) _))

/-- **A calm cell with the phase**, at most 801·Q·H before a cell of the arm. The phase is paid for the age k; the cell found is at least
as old. So the proofs which look one burning time back can begin with a cell at U-2. -/
theorem eased (fund : funded j.s) (dry : j.clearBand o a b) (now : resident j.r j.h o ⟨x,v⟩)
    (tag : Stage.WingLine.badge D dye (headAt j.r j.h ⟨x,v⟩)) {l : Time} {k : ℕ} (paid : priorPhase j.s l v k)
    (low : k+3 ≤ j.s.U) (old : k ≤ (headAt j.r j.h ⟨x,v⟩).age.val) (early : a+801*halfRead j.s ≤ v) (hi : v ≤ b) :
    ∃ y t, v ≤ t+801*halfRead j.s ∧ t ≤ v ∧ j.priorCell o l ⟨y,t⟩ ∧ Stage.WingLine.badge D dye (headAt j.r j.h ⟨y,t⟩) := by
  by_cases c : calm (headAt j.r j.h ⟨x,v⟩)
  · refine ⟨x,v,le_self_add,le_rfl,⟨now,c,?_⟩,tag⟩
    unfold age; rw [zero_mul,add_zero]
    exact phase_old paid le_rfl old
  have nc := c
  unfold calm at nc
  rw [not_or] at nc
  have late : j.s.U ≤ (headAt j.r j.h ⟨x,v⟩).age.val+2 := by
    have : ¬(headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-2 := nc.1
    omega
  obtain ⟨u,eq⟩ := exists_add_of_le (show 800*halfRead j.s ≤ v from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans early))
  rw [add_comm] at eq
  have nine : 9*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (by have := (stages j.s).1; omega : 9 ≤ j.s.Q)
  have before : a+9*j.s.high ≤ u := by
    rify at early eq nine ⊢; linarith only [early,eq,nine]
  obtain ⟨y,t,ut,tv,res,tag',cal,ag⟩ := calm_before fund dry before now tag nc.2 late eq.symm.le hi
  refine ⟨y,t,?_,tv,⟨res,cal,?_⟩,tag'⟩
  · have hr : 0 ≤ halfRead j.s := zero_le
    rify at eq ut hr ⊢; linarith only [eq,ut,hr]
  · unfold age; rw [zero_mul,add_zero]
    exact phase_old paid tv (by omega)

end
end Gacs.Paper.SteadyBirth
