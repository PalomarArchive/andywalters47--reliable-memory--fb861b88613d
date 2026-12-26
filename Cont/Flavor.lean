module

public import Cont.Cluster

/-! **The cells of a row at the last age are of one sort.** A row of a clean strip with a cell at the last age (`hot`) is a row of
germ cells with addresses in one line, or a row of the arm of one direction. A row of germ cells goes on beyond both ends of the
row, so the end cells of the two neighbour bodies are germ cells too. No whole row stands there before. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x z k : ℤ} {a N n m c : ℕ} {t v : Time} {dir : Bool}

/-- A germ cell. -/
def seedAt (j : Stage p d) (x : ℤ) (t : Time) : Prop := (atCell j.A ⟨x,t⟩).kind = .germ

/-- The side dir needs no sibling: the outer end of an arm, or the last address of a germ. -/
def shutAt (j : Stage p d) (x : ℤ) (t : Time) (dir : Bool) : Prop :=
  (¬seedAt j x t ∧ rawAt j x t%(j.s.Q:ℤ) = endAddr j.s dir) ∨ (seedAt j x t ∧ rawAt j x t = germEnd j.s dir)

namespace Site
variable (S : Site j x a N)
include S

/-- A cell which is no member keeps its kind. -/
theorem kind_keep (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    (atCell j.A ⟨x,date a m⟩).kind = (atCell j.A ⟨x,date a n⟩).kind := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ n mn ih =>
    refine (ih (by omega) fun i x y => all i x (by omega)).trans ?_
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · unfold atCell; rw [st]
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have back : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have k := (arm_motion f (by rw [←back]; exact old.1) new.1 new.2).2.1
    change (j.data x (date a n)).kind = (j.data x (date a (n+1))).kind
    rw [back]; exact k

/-- **The support step for any side which is not shut.** -/
theorem partner_open (mn : m+266*highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i))
    (old : ∀ i, m ≤ i → i ≤ n → stopAt j.s < ageOf j x (date a i) ∧ ageOf j x (date a i) < j.s.U-1)
    (opn : ¬shutAt j x (date a n) dir) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ siblings (atCell j.A ⟨x,date a i⟩) (atCell j.A ⟨Gap15.near j.A x dir,date a i⟩) dir := by
  obtain ⟨t,lo,hi,no⟩ := (actualPurge j).interrupt (S.checks nN all) (by
    change date a m+266*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+266*highN j.s ≤ a+n))
  obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) lo hi
  refine ⟨i,mi,iN,?_⟩
  have on := all i mi iN
  have age := old i mi iN
  have addr := (S.keeps iN nN fun q x y => all q (by omega) y).1
  have kd := S.kind_keep iN nN fun q x y => all q (by omega) y
  have st : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,date a i⟩ := by unfold atCell; rw [s]
  have st' : atCell j.A ⟨Gap15.near j.A x dir,t⟩ = atCell j.A ⟨Gap15.near j.A x dir,date a i⟩ := by unfold atCell; rw [s]
  have retr := S.fund.retrieved
  have opn' : ¬shutAt j x (date a i) dir := by
    unfold shutAt seedAt at opn ⊢
    rw [addr,kd]; exact opn
  have bare : ¬protectedNow (neighborsAt j.A x t).center dir := by
    change ¬protectedNow (atCell j.A ⟨x,t⟩) dir
    rw [st]
    have a1 : stopAt j.s < (atCell j.A ⟨x,date a i⟩).age.val := age.1
    rintro (⟨h,_⟩|⟨_,h|h⟩|⟨⟨b,g⟩,_,h⟩|⟨g,_,h|h⟩)
    · exact on.2 h
    · exact (a1.trans_le h.2).not_ge retr
    · exact a1.not_ge h.2
    · exact opn' (.inl ⟨fun q => by
        unfold seedAt at q
        rw [g] at q
        exact Kind.noConfusion q,h⟩)
    · exact a1.not_gt h
    · exact opn' (.inr ⟨g,h⟩)
  have cover : supportsAt (neighborsAt j.A x t) dir := by
    by_contra off
    refine no ⟨dir,⟨?_,off,bare⟩,.inr (.inl ?_)⟩
    · change (atCell j.A ⟨x,t⟩).kind.live
      rw [st]; exact on.1
    · change (atCell j.A ⟨x,t⟩).kind ≠ .member
      rw [st]; exact on.2
  have kin := (Locus.contact cover).1
  change siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨Gap15.near j.A x dir,t⟩) dir at kin
  rwa [st,st'] at kin

/-- **From a site to the next**, on any side which is not shut: the next cell has the next address, it is a germ cell if and
only if the first is one, and it is almost as old. -/
theorem beyond (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N) (on : arm j x (date a n))
    (last : j.s.U ≤ ageOf j x (date a n)+1+c) (small : c+6 ≤ 1000000*j.s.Q) (late : 533*highN j.s ≤ n)
    (opn : ¬shutAt j x (date a n) dir) :
    ∃ i, i ≤ n ∧ n ≤ i+533*highN j.s ∧ (j.A.F (j.A.h (Gap15.near j.A x dir) (date a i))).kind.live ∧
      rawAt j (Gap15.near j.A x dir) (date a i) = rawAt j x (date a n)+Twelve.sign dir ∧
      (seedAt j x (date a n) ↔ seedAt j (Gap15.near j.A x dir) (date a i)) ∧
      j.s.U ≤ ageOf j (Gap15.near j.A x dir) (date a i)+1+(c+6) := by
  have all := S.veteran short nN on last (by omega)
  have two := two_le j
  have hp := (low_pos j.s).trans_le (low_high j.s)
  have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit S.fund).2.2 |> fun h => by
    simpa [shrinkAges] using h
  have ages (i : ℕ) (l : n ≤ i+533*highN j.s) (e : i ≤ n) : j.s.U ≤ ageOf j x (date a i)+1+(c+5) := by
    have sp := S.speed e nN fun q _ y => all q y
    have top := tread_low (j.data x (date a n))
    have bot := tread_high (j.data x (date a i))
    have r := ratio j.s
    unfold ageOf at last ⊢
    by_contra! far
    have gap : tread (j.data x (date a i))+660 ≤ tread (j.data x (date a n)) := by omega
    have := Nat.mul_le_mul_left (lowN j.s) gap
    simp only [mul_add] at this sp
    omega
  have same (i : ℕ) (e : i ≤ n) := S.keeps (m := i) e nN fun q _ y => all q y
  have kd (i : ℕ) (e : i ≤ n) := S.kind_keep (m := i) e nN fun q _ y => all q y
  have opn' : ¬shutAt j x (date a (n-267*highN j.s)) dir := by
    unfold shutAt seedAt at opn ⊢
    rw [(same _ (by omega)).1,kd _ (by omega)]; exact opn
  obtain ⟨i,mi,iN,kin⟩ := S.partner_open (m := n-533*highN j.s) (n := n-267*highN j.s) (dir := dir) (by omega) (by omega)
    (fun q _ y => all q (by omega)) (fun q lo hi => ⟨by have := ages q (by omega) (by omega); omega,by
      have ne := burnt S (m := q) (n := n) (by omega) nN fun r _ y => all r y
      have lt : ageOf j x (date a q) < j.s.U := (j.data x (date a q)).repair.age.isLt
      omega⟩) opn'
  have ai := ages i (by omega) (by omega)
  have ne := burnt S (m := i) (n := n) (by omega) nN fun r _ y => all r y
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · have := h.2.1
      change ageOf j x (date a i) = 0 at this
      omega
    · exact ne h.2.2)
  obtain ⟨time,addr,germ,_⟩ := sib
  have near : ageOf j x (date a i) ≤ ageOf j (Gap15.near j.A x dir) (date a i)+1 := by
    rcases time with ⟨_,h⟩|⟨_,h⟩
    · exact h.2
    · exact h.1.trans (Nat.le_succ _)
  refine ⟨i,by omega,by omega,kin.2.1,?_,?_,by omega⟩
  · rw [←(same i (by omega)).1]; exact addr
  · unfold seedAt
    rw [←kd i (by omega)]; exact germ

end Site

/-- With an age at most c below the last one: along the row in one direction, with the addresses and the sort. -/
theorem Rowsites.track_by (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1+c) (cQ : c ≤ 100000*j.s.Q)
    (late : 533*(j.s.Q*highN j.s) ≤ n) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (dir : Bool) (r : ℕ) (rQ : r < j.s.Q)
    (l0 : 0 ≤ k+r*Twelve.sign dir) (lQ : k+r*Twelve.sign dir < j.s.Q) :
    ∃ i, i ≤ n ∧ n ≤ i+533*(r*highN j.s) ∧ arm j (pt j z (k+r*Twelve.sign dir)) (date a i) ∧
      rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i) = rawAt j (pt j z k) (date a n)+r*Twelve.sign dir ∧
      (seedAt j (pt j z k) (date a n) ↔ seedAt j (pt j z (k+r*Twelve.sign dir)) (date a i)) ∧
      j.s.U ≤ ageOf j (pt j z (k+r*Twelve.sign dir)) (date a i)+1+(c+6*r) := by
  have split := Int.emod_add_mul_ediv (rawAt j (pt j z k) (date a n)) (j.s.Q:ℤ)
  rw [on.2] at split
  induction r with
  | zero => exact ⟨n,le_rfl,by omega,by simpa using on.1,by simp,by simp,by simpa using last⟩
  | succ r ih =>
    have b : 0 ≤ k+r*Twelve.sign dir ∧ k+r*Twelve.sign dir < j.s.Q := by
      cases dir <;> simp only [Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at l0 lQ ⊢ <;> push_cast at l0 lQ <;>
        constructor <;> omega
    obtain ⟨i,x,y,w,ra,kd,g⟩ := ih (by omega) b.1 b.2
    have e : k+((r+1:ℕ):ℤ)*Twelve.sign dir = mate (k+r*Twelve.sign dir) dir := by
      cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring
    have m1 := Nat.mul_le_mul_right (highN j.s) (show r+1 ≤ j.s.Q by omega)
    rw [Nat.add_mul,Nat.one_mul] at m1
    have S := R _ b.1 b.2
    have late' : 533*highN j.s ≤ i := by omega
    have two := two_le j
    have idx : rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i)%(j.s.Q:ℤ) = k+r*Twelve.sign dir := by
      rw [ra,←split,show k+(j.s.Q:ℤ)*(rawAt j (pt j z k) (date a n)/(j.s.Q:ℤ))+r*Twelve.sign dir =
        k+r*Twelve.sign dir+(j.s.Q:ℤ)*(rawAt j (pt j z k) (date a n)/(j.s.Q:ℤ)) by ring,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt b.1 b.2]
    have ends : k+r*Twelve.sign dir ≠ endAddr j.s dir := by
      rw [e] at l0 lQ
      intro q
      rw [q] at l0 lQ
      unfold endAddr at l0 lQ
      cases dir <;> simp only [mate,Bool.false_eq_true,ite_false,ite_true] at l0 lQ <;> omega
    have opn : ¬shutAt j (pt j z (k+r*Twelve.sign dir)) (date a i) dir := by
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact ends (idx.symm.trans h)
      · rw [h] at idx
        refine ends (idx.symm.trans ?_)
        unfold germEnd endAddr
        cases dir
        · simp
        · simp only [ite_true]
          rw [show 3*(j.s.Q:ℤ)-1 = ((j.s.Q:ℤ)-1)+(j.s.Q:ℤ)*2 by ring,Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by omega)]
    have ai : aimed j z (k+r*Twelve.sign dir) (date a i) := ⟨w,idx⟩
    obtain ⟨i',x',y',w',ra',kd',g'⟩ := S.beyond (c := c+6*r) short (x.trans nN) w g (by omega) late' opn
    rw [near_mate] at w' ra' kd' g'
    have out : arm j (pt j z (mate (k+r*Twelve.sign dir) dir)) (date a i') := by
      rw [e] at l0 lQ
      obtain ⟨i₂,_,_,q,_⟩ := S.across (c := c+6*r) (dir := dir) short (x.trans nN) ai g (by omega) late' b.1 b.2 l0 lQ
      refine ⟨w',fun mem => ?_⟩
      have law' := j.legal_read (pt j z (mate (k+r*Twelve.sign dir) dir)) (date a i')
      change Twelve.legal (atCell j.A ⟨pt j z (mate (k+r*Twelve.sign dir) dir),date a i'⟩).toHead at law'
      have mem : (atCell j.A ⟨pt j z (mate (k+r*Twelve.sign dir) dir),date a i'⟩).kind = .member := mem
      have in' : 0 ≤ rawAt j (pt j z (mate (k+r*Twelve.sign dir) dir)) (date a i') ∧
          rawAt j (pt j z (mate (k+r*Twelve.sign dir) dir)) (date a i') < j.s.Q := by
        simp only [Twelve.legal,mem] at law'
        exact law'
      have law := j.legal_read (pt j z (k+r*Twelve.sign dir)) (date a i)
      change Twelve.legal (atCell j.A ⟨pt j z (k+r*Twelve.sign dir),date a i⟩).toHead at law
      have ns : (atCell j.A ⟨pt j z (k+r*Twelve.sign dir),date a i⟩).kind ≠ .germ := fun h => by
        have := kd'.mp h
        unfold seedAt at this
        rw [mem] at this; cases this
      have m1 : (atCell j.A ⟨pt j z (k+r*Twelve.sign dir),date a i⟩).kind.live := w.1
      have m2 : (atCell j.A ⟨pt j z (k+r*Twelve.sign dir),date a i⟩).kind ≠ .member := w.2
      have zero : 0 ≤ rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i) ∧
          rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i) < j.s.Q := by
        have s2 := Int.emod_add_mul_ediv (rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i)) (j.s.Q:ℤ)
        rw [idx] at s2
        generalize rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i)/(j.s.Q:ℤ) = q at s2
        have pos : (0:ℤ) < j.s.Q := by omega
        have q0 : q = 0 := by
          by_contra q0
          rcases lt_or_gt_of_ne q0 with h|h
          · have : (j.s.Q:ℤ)*q ≤ (j.s.Q:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) pos.le
            cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
          · have : (j.s.Q:ℤ)*1 ≤ (j.s.Q:ℤ)*q := mul_le_mul_of_nonneg_left (by omega) pos.le
            cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
        subst q0
        rw [mul_zero,add_zero] at s2
        rw [←s2]; exact b
      cases gk : (atCell j.A ⟨pt j z (k+r*Twelve.sign dir),date a i⟩).kind with
      | vac => exact m1.1 gk
      | latent => exact m1.2 gk
      | germ => exact ns gk
      | member => exact m2 gk
      | channel s =>
        simp only [Twelve.legal,gk] at law
        have h : Twelve.arm j.s s (rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i)) := law.2.1
        cases s <;> simp only [Twelve.arm,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
      | growth s =>
        simp only [Twelve.legal,gk] at law
        have h : Twelve.arm j.s s (rawAt j (pt j z (k+r*Twelve.sign dir)) (date a i)) := law.2
        cases s <;> simp only [Twelve.arm,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
    rw [e]
    refine ⟨i',by omega,?_,out,?_,kd.trans kd',by omega⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · rw [ra',ra]; push_cast; ring

/-- **All cells of a row at most c ages below the last one are in one line and of one sort**, at all dates up to 533 Q upper dwells before. -/
theorem Rowsites.line_by (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1+c) (cQ : c ≤ 100000*j.s.Q)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) (mn : m+533*(j.s.Q*highN j.s) ≤ n) :
    arm j (pt j z l) (date a m) ∧ rawAt j (pt j z l) (date a m) = rawAt j (pt j z k) (date a n)+(l-k) ∧
      (seedAt j (pt j z k) (date a n) ↔ seedAt j (pt j z l) (date a m)) ∧
      ∃ i, m ≤ i ∧ i ≤ n ∧ n ≤ i+533*(j.s.Q*highN j.s) ∧ (∀ q, q ≤ i → arm j (pt j z l) (date a q)) ∧
        j.s.U ≤ ageOf j (pt j z l) (date a i)+1+(c+6*j.s.Q) := by
  obtain ⟨dir,r,e,rQ⟩ : ∃ (dir : Bool) (r : ℕ), l = k+r*Twelve.sign dir ∧ r < j.s.Q := by
    rcases le_total k l with h|h
    · exact ⟨true,(l-k).toNat,by simp only [Twelve.sign,ite_true]; omega,by omega⟩
    · exact ⟨false,(k-l).toNat,by simp only [Twelve.sign,Bool.false_eq_true,ite_false]; omega,by omega⟩
  subst e
  obtain ⟨i,x,y,w,ra,kd,g⟩ := R.track_by short nN on last cQ (by omega) k0 kQ dir r rQ l0 lQ
  have S := R _ l0 lQ
  have m1 := Nat.mul_le_mul_right (highN j.s) rQ.le
  have all := S.veteran short (by omega) w g (by omega)
  refine ⟨all m (by omega),?_,?_,i,by omega,x,by omega,all,by omega⟩
  · rw [(S.keeps (m := m) (n := i) (by omega) (by omega) fun q _ y => all q y).1,ra]; ring
  · rw [kd]
    unfold seedAt
    rw [S.kind_keep (m := m) (n := i) (by omega) (by omega) fun q _ y => all q y]

/-- **All cells of a row at the last age are in one line and of one sort**, at all dates up to 533 Q upper dwells before. -/
theorem Rowsites.line (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) (mn : m+533*(j.s.Q*highN j.s) ≤ n) :
    arm j (pt j z l) (date a m) ∧ rawAt j (pt j z l) (date a m) = rawAt j (pt j z k) (date a n)+(l-k) ∧
      (seedAt j (pt j z k) (date a n) ↔ seedAt j (pt j z l) (date a m)) ∧
      ∃ i, m ≤ i ∧ i ≤ n ∧ n ≤ i+533*(j.s.Q*highN j.s) ∧ (∀ q, q ≤ i → arm j (pt j z l) (date a q)) ∧
        j.s.U ≤ ageOf j (pt j z l) (date a i)+1+6*j.s.Q := by
  simpa only [Nat.zero_add] using R.line_by (c := 0) short nN on last (Nat.zero_le _) k0 kQ l0 lQ mn

end
end Gacs.Paper.SteadyBirth
